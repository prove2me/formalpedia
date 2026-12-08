-- Prove2me | solution 1 for RRV16.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:37:50.843556+00:00
-- url     : https://prove2.me/submissions/3772245c-f70b-44a9-9ad2-1a05c95c8d85

import Definitions.hex_43.hex_83.Def_RRV16_Interaction

open RRV16 MeasureTheory ProbabilityTheory

theorem solution {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) :
    (∑' y, ((G.law b h) y).toReal *
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal)) ≤
      G.eps h * (Real.exp (G.eps h) - 1) / 2 := by
  classical
  let : MeasurableSpace Y := ⊤
  let p := G.law b h
  let q := G.law (!b) h
  let L := fun y : Y => Real.log ((p y).toReal / (q y).toReal)
  let e := G.eps h
  have he : 0 ≤ e := G.eps_nonneg h
  have dom (c : Bool) (y : Y) : ((G.law c h) y).toReal ≤
      Real.exp e * ((G.law (!c) h) y).toReal := by
    simpa [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((G.law (!c) h).apply_ne_top y)) (G.pure_dp c h y)
  have pair (y : Y) : (p y).toReal ≤ Real.exp e * (q y).toReal ∧
      (q y).toReal ≤ Real.exp e * (p y).toReal := ⟨dom b y, by simpa [p, q] using dom (!b) y⟩
  have qpos (y : Y) (hp : 0 < (p y).toReal) : 0 < (q y).toReal := by
    by_contra! hn
    have d := (pair y).1
    rw [le_antisymm hn ENNReal.toReal_nonneg, mul_zero] at d
    linarith
  have bounded (y : Y) : L y ∈ Set.Icc (-e) e := by
    obtain ⟨hpq,hqp⟩ := pair y
    by_cases hp : (p y).toReal = 0
    · simpa [L, hp] using (show 0 ∈ Set.Icc (-e) e from ⟨by linarith, he⟩)
    have hp' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hq' := qpos y hp'
    have t₁ := (Real.log_le_iff_le_exp (div_pos hp' hq')).2 ((div_le_iff₀ hq').2 hpq)
    have t₂ := (Real.log_le_iff_le_exp (div_pos hq' hp')).2 ((div_le_iff₀ hp').2 hqp)
    change -e ≤ Real.log ((p y).toReal / (q y).toReal) ∧ _
    constructor
    · rw [Real.log_div hp'.ne' hq'.ne']
      rw [Real.log_div hq'.ne' hp'.ne'] at t₂
      linarith
    · exact t₁
  let m := ∫ y, L y ∂p.toMeasure
  have hI : Integrable L p.toMeasure :=
    Integrable.of_mem_Icc (-e) e Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall bounded)
  have meanEq : m = ∑' y, (p y).toReal * L y := by
    simpa [m,smul_eq_mul] using PMF.integral_eq_tsum p L hI
  have g := hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall bounded)
  let f := fun y => Real.exp (-1 * (L y - m))
  have gi : Integrable f p.toMeasure := g.integrable_exp_mul (-1)
  have gu : (∫ y, f y ∂p.toMeasure) ≤ Real.exp (e^2/2) := by
    have v := g.mgf_le (-1)
    simp only [mgf, sub_neg_eq_add, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg he he), NNReal.coe_ofNat] at v
    convert v using 1
    congr 1
    ring
  have atom (y : Y) : (p y).toReal * f y = (q y).toReal * Real.exp m := by
    by_cases hz : (p y).toReal = 0
    · have z := (pair y).2
      rw [hz, mul_zero] at z
      simp [hz, le_antisymm z ENNReal.toReal_nonneg]
    have hp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have hq := qpos y hp
    dsimp only [f]
    rw [show -1 * (L y - m) = m - L y by ring, Real.exp_sub]
    simp only [L, Real.exp_log (div_pos hp hq)]
    field_simp
  have integralEq : (∫ y, f y ∂p.toMeasure) = Real.exp m := by
    rw [PMF.integral_eq_tsum p f gi]
    simp only [smul_eq_mul, atom, tsum_mul_right, ← ENNReal.tsum_toReal_eq q.apply_ne_top,
      q.tsum_coe, ENNReal.toReal_one, one_mul]
  rw [integralEq] at gu
  have hm := Real.exp_le_exp.mp gu
  change (∑' y, (p y).toReal * L y) ≤ e * (Real.exp e - 1) / 2
  rw [← meanEq]
  have hlinear := Real.add_one_le_exp e
  nlinarith [mul_nonneg he (show 0 ≤ Real.exp e - 1 - e by linarith)]
