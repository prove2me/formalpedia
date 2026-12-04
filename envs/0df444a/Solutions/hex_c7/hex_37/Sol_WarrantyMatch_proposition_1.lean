-- Prove2me | solution 1 for WarrantyMatch.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T22:22:17.632469+00:00
-- url     : https://prove2.me/submissions/0194424e-042c-4d26-a6fa-19bf275f4cbd

import Mathlib
import Definitions.hex_60.hex_bf.Def_WarrantyMatch_Model
import Theorems.hex_54.hex_9c.Thm_WarrantyMatch_conditional_bound
import Theorems.hex_b6.hex_a0.Thm_WarrantyMatch_moment_identity

open MeasureTheory ProbabilityTheory Finset WarrantyMatch

private noncomputable def pFun (t : ℤ) (l : ℕ) (ε : ℝ) (u : ℤ) : ℝ :=
  if t - (l : ℤ) - 1 ≤ u then
    (1 + ((l : ℝ) + 1) * ε) / 2 - ((t - u : ℤ) : ℝ) * ε
  else
    (1 - ((l : ℝ) + 1) * ε) / 2

private lemma pFun_bounds {t : ℤ} {l : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ((l : ℝ) + 1) * ε ≤ 1) {u : ℤ} (hu : u ≤ t) :
    0 ≤ pFun t l ε u ∧ pFun t l ε u ≤ 1 := by
  have hlε0 : 0 ≤ ((l : ℝ) + 1) * ε := by positivity
  unfold pFun
  split_ifs with h
  · have htu0 : (0 : ℝ) ≤ ((t - u : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ t - u := by omega
      exact_mod_cast this
    have htu1 : ((t - u : ℤ) : ℝ) ≤ (l : ℝ) + 1 := by
      have : t - u ≤ (l : ℤ) + 1 := by omega
      exact_mod_cast this
    have hmul0 : 0 ≤ ((t - u : ℤ) : ℝ) * ε := mul_nonneg htu0 hε0
    have hmul1 : ((t - u : ℤ) : ℝ) * ε ≤ ((l : ℝ) + 1) * ε :=
      mul_le_mul_of_nonneg_right htu1 hε0
    constructor <;> linarith
  · constructor <;> linarith

private lemma pFun_step {t : ℤ} {l : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (u : ℤ) :
    |pFun t l ε (u + 1) - pFun t l ε u| ≤ ε := by
  unfold pFun
  by_cases h1 : t - (l : ℤ) - 1 ≤ u
  · have h2 : t - (l : ℤ) - 1 ≤ u + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hcast : ((t - (u + 1) : ℤ) : ℝ) = ((t - u : ℤ) : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    have hdiff : ((1 + ((l : ℝ) + 1) * ε) / 2 - (((t - u : ℤ) : ℝ) - 1) * ε) -
        ((1 + ((l : ℝ) + 1) * ε) / 2 - ((t - u : ℤ) : ℝ) * ε) = ε := by ring
    rw [hdiff, abs_of_nonneg hε0]
  · by_cases h2 : t - (l : ℤ) - 1 ≤ u + 1
    · simp only [h1, h2, ↓reduceIte]
      have heq : t - (u + 1) = (l : ℤ) + 1 := by omega
      rw [heq]
      have hcast : (((l : ℤ) + 1 : ℤ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : (1 + ((l : ℝ) + 1) * ε) / 2 - ((l : ℝ) + 1) * ε -
          (1 - ((l : ℝ) + 1) * ε) / 2 = 0 := by ring
      rw [hdiff, abs_zero]
      exact hε0
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      exact hε0

private noncomputable def twoPt (t : ℤ) (Tw : ℕ) (p : ℝ) : Measure ℤ :=
  ENNReal.ofReal (1 - p) • Measure.dirac t + ENNReal.ofReal p • Measure.dirac (t + (Tw : ℤ))

private lemma twoPt_isProbabilityMeasure (t : ℤ) (Tw : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPt t Tw p) := by
  constructor
  simp only [twoPt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  simp

private lemma twoPt_Iic_toReal (t : ℤ) (Tw : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℤ) :
    (twoPt t Tw p {x | x ≤ k}).toReal =
      if k < t then 0 else if k < t + (Tw : ℤ) then 1 - p else 1 := by
  have hmeas : MeasurableSet {x : ℤ | x ≤ k} := MeasurableSet.of_discrete
  simp only [twoPt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hmeas, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul]
  by_cases hkt : k < t
  · have h1 : ¬(t ≤ k) := by omega
    have h2 : ¬(t + (Tw : ℤ) ≤ k) := by omega
    simp [hkt, h1, h2]
  · by_cases hktw : k < t + (Tw : ℤ)
    · have h1 : t ≤ k := by omega
      have h2 : ¬(t + (Tw : ℤ) ≤ k) := by omega
      simp [hkt, hktw, h1, h2, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    · have h1 : t ≤ k := by omega
      have h2 : t + (Tw : ℤ) ≤ k := by omega
      simp only [hkt, hktw, h1, h2, ↓reduceIte, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
      simp

private noncomputable def geomMeas (q : ℝ) : Measure ℕ :=
  Measure.sum (fun k : ℕ => ENNReal.ofReal ((1 - q) ^ k * q) • Measure.dirac (k + 1))

private lemma geomMeas_isProbabilityMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (geomMeas q) := by
  constructor
  rw [geomMeas, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal ((1 - q) ^ k * q) • Measure.dirac (k + 1)) Set.univ =
        ENNReal.ofReal ((1 - q) ^ k * q) := by
    intro k; simp
  simp_rw [hterm]
  have hsum : HasSum (fun k : ℕ => (1 - q) ^ k * q) 1 := by
    have h := (hasSum_geometric_of_lt_one (r := 1 - q) (by linarith) (by linarith)).mul_right q
    have hval : (1 - (1 - q))⁻¹ * q = 1 := by
      have : 1 - (1 - q) = q := by ring
      rw [this, inv_mul_cancel₀ hq0.ne']
    rwa [hval] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]

private lemma geomMeas_singleton_toReal {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    (geomMeas q {z : ℕ | z = k + 1}).toReal = (1 - q) ^ k * q := by
  have hmeas : MeasurableSet {z : ℕ | z = k + 1} := MeasurableSet.of_discrete
  rw [geomMeas, Measure.sum_apply _ hmeas]
  have hsingle : ∀ j : ℕ, j ≠ k →
      (ENNReal.ofReal ((1 - q) ^ j * q) • Measure.dirac (j + 1)) {z : ℕ | z = k + 1} = 0 := by
    intro j hjk
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hmeas,
      Set.indicator, Set.mem_ofPred_eq, smul_eq_mul]
    simp [hjk]
  rw [tsum_eq_single k hsingle]
  simp only [Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hmeas,
    Set.indicator, Set.mem_ofPred_eq, ↓reduceIte, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) _) hq0.le)

private lemma cost_twoPt_lintegral (t : ℤ) (Tw : ℕ) {β p1 p2 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1) (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1) :
    ∫⁻ xy : ℤ × ℤ, ENNReal.ofReal (cost β t xy.1 xy.2) ∂((twoPt t Tw p1).prod (twoPt t Tw p2)) =
      ENNReal.ofReal ((1 - p1) * p2 * (β * (Tw : ℝ))) := by
  have : IsProbabilityMeasure (twoPt t Tw p1) := twoPt_isProbabilityMeasure t Tw hp1_0 hp1_1
  have : IsProbabilityMeasure (twoPt t Tw p2) := twoPt_isProbabilityMeasure t Tw hp2_0 hp2_1
  have hmeas : Measurable (fun xy : ℤ × ℤ => ENNReal.ofReal (cost β t xy.1 xy.2)) :=
    measurable_of_countable _
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ x : ℤ,
      ∫⁻ y : ℤ, ENNReal.ofReal (cost β t x y) ∂(twoPt t Tw p2) =
        ENNReal.ofReal (1 - p2) * ENNReal.ofReal (cost β t x t) +
          ENNReal.ofReal p2 * ENNReal.ofReal (cost β t x (t + (Tw : ℤ))) := by
    intro x
    simp only [twoPt, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simp_rw [hinner]
  simp only [twoPt, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hc1 : cost β t t t = 0 := by simp [cost, uncovered]
  have hc2 : cost β t (t + (Tw : ℤ)) t = 0 := by
    simp only [cost, uncovered]
    have hmax : max (t + (Tw : ℤ)) t = t + (Tw : ℤ) := max_eq_left (by omega)
    rw [hmax]
    have hsub : max (t - (t + (Tw : ℤ))) 0 = 0 := max_eq_right (by omega)
    rw [hsub]; simp
  have hc3 : cost β t (t + (Tw : ℤ)) (t + (Tw : ℤ)) = 0 := by
    simp only [cost, uncovered]
    have hmax : max (t + (Tw : ℤ)) t = t + (Tw : ℤ) := max_eq_left (by omega)
    rw [hmax, sub_self, max_self]; simp
  have hc4 : cost β t t (t + (Tw : ℤ)) = β * (Tw : ℝ) := by
    simp only [cost, uncovered, max_self]
    have hsub : max (t + (Tw : ℤ) - t) 0 = (Tw : ℤ) := by
      have : t + (Tw : ℤ) - t = (Tw : ℤ) := by omega
      rw [this, max_eq_left (by omega)]
    rw [hsub]; simp
  rw [hc1, hc2, hc3, hc4]
  simp only [ENNReal.ofReal_zero, mul_zero, zero_add, add_zero]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1_1),
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hp1_1) hp2_0)]

private lemma tightness_witness (ε β d y : ℝ) (Tw l : ℕ) (t : ℤ)
    (hβ : 0 ≤ β) (hd : 0 < d) (hy : 0 ≤ y)
    (hε0 : 0 ≤ ε) (hε1 : ((l : ℝ) + 1) * ε ≤ 1) (hcase : ε = 0 ∨ y = 0) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (D' : ℤ → Ω' → ℤ) (Z' : Ω' → ℕ),
      Admissible P' D' ε Tw t ∧ IsGeomTrials P' Z' (d / (y + d)) ∧
      IndepFun Z' (fun ω (u : Set.Iic t) => D' u ω) P' ∧
      ∫ ω, cost β t (D' (t - l - Z' ω) ω) (D' t ω) ∂P' =
        ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * β * Tw := by
  have hyd : 0 < y + d := by linarith
  set q : ℝ := d / (y + d)
  have hq0 : 0 < q := div_pos hd hyd
  have hq1 : q ≤ 1 := (div_le_one hyd).mpr (by linarith)
  set ν : Set.Iic t → Measure ℤ := fun u => twoPt t Tw (pFun t l ε u.1)
  have hνprob : ∀ u : Set.Iic t, IsProbabilityMeasure (ν u) := fun u =>
    twoPt_isProbabilityMeasure t Tw
      (pFun_bounds hε0 hε1 u.2).1 (pFun_bounds hε0 hε1 u.2).2
  set μZ : Measure ℕ := geomMeas q
  have hμZprob : IsProbabilityMeasure μZ := geomMeas_isProbabilityMeasure hq0 hq1
  set μD : Measure (Set.Iic t → ℤ) := Measure.infinitePi ν
  set P' : Measure (ℕ × (Set.Iic t → ℤ)) := μZ.prod μD
  let D' : ℤ → (ℕ × (Set.Iic t → ℤ)) → ℤ := fun u ω => if h : u ≤ t then ω.2 ⟨u, h⟩ else t
  let Z' : (ℕ × (Set.Iic t → ℤ)) → ℕ := Prod.fst
  have hD'_apply : ∀ (u : Set.Iic t) (ω : ℕ × (Set.Iic t → ℤ)), D' u.1 ω = ω.2 u := by
    intro u ω
    have hu : u.1 ≤ t := Set.mem_Iic.mp u.2
    simp only [D', hu, ↓reduceDIte]
  have hmeasD : ∀ u ≤ t, Measurable (D' u) := by
    intro u hu
    have heq : D' u = fun ω : ℕ × (Set.Iic t → ℤ) => ω.2 ⟨u, Set.mem_Iic.mpr hu⟩ := by
      ext ω; simp only [D', hu, ↓reduceDIte]
    rw [heq]
    exact (measurable_pi_apply (⟨u, Set.mem_Iic.mpr hu⟩ : Set.Iic t)).comp measurable_snd
  have hmap_fst : P'.map Prod.fst = μZ := by
    simp [P', Measure.map_fst_prod]
  have hmap_snd : P'.map Prod.snd = μD := by
    simp [P', Measure.map_snd_prod]
  have hmap_u : ∀ u : Set.Iic t, P'.map (D' u.1) = ν u := by
    intro u
    have heq : D' u.1 = (fun f : Set.Iic t → ℤ => f u) ∘ Prod.snd := by
      ext ω; exact hD'_apply u ω
    rw [heq, ← Measure.map_map (measurable_pi_apply u) measurable_snd, hmap_snd]
    exact Measure.infinitePi_map_eval ν u
  refine ⟨ℕ × (Set.Iic t → ℤ), inferInstance, P', inferInstance, D', Z', ?_, ?_, ?_, ?_⟩
  · -- Admissible P' D' ε Tw t
    have hindep : iIndepFun (fun u : Set.Iic t => D' u.1) P' := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun u : Set.Iic t => hmeasD u.1 (Set.mem_Iic.mp u.2))]
      have heq : (fun ω : ℕ × (Set.Iic t → ℤ) => fun u : Set.Iic t => D' u.1 ω) = Prod.snd := by
        ext ω u; exact hD'_apply u ω
      rw [heq, hmap_snd]
      simp_rw [hmap_u]
      rfl
    have hcdf : ∀ u ≤ t, ∀ k : ℤ,
        (P' {ω | D' u ω ≤ k}).toReal =
          if k < t then 0 else if k < t + (Tw : ℤ) then 1 - pFun t l ε u else 1 := by
      intro u hu k
      have hmeas_k : MeasurableSet {x : ℤ | x ≤ k} := MeasurableSet.of_discrete
      have hpre : {ω : ℕ × (Set.Iic t → ℤ) | D' u ω ≤ k} = (D' u) ⁻¹' {x : ℤ | x ≤ k} := rfl
      rw [hpre, ← Measure.map_apply (hmeasD u hu) hmeas_k, hmap_u ⟨u, Set.mem_Iic.mpr hu⟩]
      exact twoPt_Iic_toReal t Tw (pFun_bounds hε0 hε1 hu).1 (pFun_bounds hε0 hε1 hu).2 k
    have hdrift : KSDrift P' D' ε t := by
      intro u hu k
      have hu1 : u + 1 ≤ t := hu
      have hu0 : u ≤ t := by omega
      rw [hcdf (u + 1) hu1 k, hcdf u hu0 k]
      split_ifs
      · simp [hε0]
      · have hsub : (1 - pFun t l ε (u + 1)) - (1 - pFun t l ε u) =
            -(pFun t l ε (u + 1) - pFun t l ε u) := by ring
        rw [hsub, abs_neg]
        exact pFun_step hε0 u
      · simp [hε0]
    have hsupp : ∀ u ≤ t, ∀ᵐ ω ∂P', D' u ω ≤ t + (Tw : ℤ) := by
      intro u hu
      rw [ae_iff]
      have hmeas_s : MeasurableSet {x : ℤ | ¬(x ≤ t + (Tw : ℤ))} := MeasurableSet.of_discrete
      have hpre : {ω : ℕ × (Set.Iic t → ℤ) | ¬(D' u ω ≤ t + (Tw : ℤ))} =
          (D' u) ⁻¹' {x : ℤ | ¬(x ≤ t + (Tw : ℤ))} := rfl
      rw [hpre, ← Measure.map_apply (hmeasD u hu) hmeas_s, hmap_u ⟨u, Set.mem_Iic.mpr hu⟩]
      simp only [ν, twoPt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hmeas_s, Set.indicator, Set.mem_ofPred_eq, smul_eq_mul]
      have h1 : t ≤ t + (Tw : ℤ) := by omega
      simp [h1]
    exact ⟨hmeasD, hindep, hdrift, hsupp⟩
  · -- IsGeomTrials P' Z' q
    refine ⟨measurable_fst, fun k => ?_⟩
    have hmeas_k : MeasurableSet {z : ℕ | z = k + 1} := MeasurableSet.of_discrete
    have hpre : {ω : ℕ × (Set.Iic t → ℤ) | Z' ω = k + 1} = Prod.fst ⁻¹' {z : ℕ | z = k + 1} := rfl
    rw [hpre, ← Measure.map_apply measurable_fst hmeas_k, hmap_fst]
    exact geomMeas_singleton_toReal hq0 hq1 k
  · -- IndepFun Z' (fun ω (u : Set.Iic t) => D' u ω) P'
    have heq : (fun ω : ℕ × (Set.Iic t → ℤ) => fun u : Set.Iic t => D' u.1 ω) = Prod.snd := by
      ext ω u; exact hD'_apply u ω
    rw [heq]
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hid : (fun ω : ℕ × (Set.Iic t → ℤ) => (Z' ω, ω.2)) = id := by ext ω <;> rfl
    rw [hid, Measure.map_id, show P'.map Z' = μZ from hmap_fst, hmap_snd]
  · -- Exact expected cost equality
    have hcost_nonneg : ∀ ω : ℕ × (Set.Iic t → ℤ),
        0 ≤ cost β t (D' (t - l - Z' ω) ω) (D' t ω) := by
      intro ω
      simp only [cost, uncovered]
      exact mul_nonneg hβ (by exact_mod_cast le_max_right _ (0 : ℤ))
    have hmeas_DZ : Measurable (fun ω : ℕ × (Set.Iic t → ℤ) => D' (t - (l : ℤ) - (Z' ω : ℤ)) ω) := by
      intro s _
      have hpre : (fun ω : ℕ × (Set.Iic t → ℤ) => D' (t - (l : ℤ) - (Z' ω : ℤ)) ω) ⁻¹' s =
          ⋃ z : ℕ, ({ω : ℕ × (Set.Iic t → ℤ) | Z' ω = z} ∩ D' (t - (l : ℤ) - (z : ℤ)) ⁻¹' s) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h; exact ⟨Z' ω, rfl, h⟩
        · rintro ⟨z, rfl, h⟩; exact h
      rw [hpre]
      refine MeasurableSet.iUnion fun z => ?_
      exact (measurable_fst (measurableSet_singleton z)).inter
        ((hmeasD (t - (l : ℤ) - (z : ℤ)) (by omega)) MeasurableSet.of_discrete)
    have hmeas_cost : Measurable (fun ω : ℕ × (Set.Iic t → ℤ) =>
        cost β t (D' (t - l - Z' ω) ω) (D' t ω)) := by
      have hsub : Measurable (fun ω : ℕ × (Set.Iic t → ℤ) =>
          max (D' t ω - max (D' (t - (l : ℤ) - (Z' ω : ℤ)) ω) t) 0) :=
        ((hmeasD t le_rfl).sub (hmeas_DZ.max measurable_const)).max measurable_const
      exact measurable_const.mul ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hsub)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hcost_nonneg)
          hmeas_cost.aestronglyMeasurable]
    have hmeas_enn : Measurable (fun ω : ℕ × (Set.Iic t → ℤ) =>
        ENNReal.ofReal (cost β t (D' (t - l - Z' ω) ω) (D' t ω))) :=
      ENNReal.measurable_ofReal.comp hmeas_cost
    have hlint : ∫⁻ ω : ℕ × (Set.Iic t → ℤ),
        ENNReal.ofReal (cost β t (D' (t - l - Z' ω) ω) (D' t ω)) ∂P' =
        ∑' k : ℕ, ENNReal.ofReal ((1 - q) ^ k * q) *
          ENNReal.ofReal ((1 - pFun t l ε (t - (l : ℤ) - ((k + 1 : ℕ) : ℤ))) *
            pFun t l ε t * (β * (Tw : ℝ))) := by
      rw [lintegral_prod _ hmeas_enn.aemeasurable]
      simp only [μZ, geomMeas, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul]
      refine tsum_congr fun k => ?_
      congr 1
      set u : ℤ := t - (l : ℤ) - ((k + 1 : ℕ) : ℤ)
      have hu : u ≤ t := by omega
      have hne : (⟨u, Set.mem_Iic.mpr hu⟩ : Set.Iic t) ≠ ⟨t, Set.mem_Iic.mpr le_rfl⟩ := by
        intro h
        have hval : u = t := congrArg Subtype.val h
        dsimp [u] at hval
        push_cast at hval
        omega
      have hfn : (fun f : Set.Iic t → ℤ =>
          ENNReal.ofReal (cost β t (D' u (k + 1, f)) (D' t (k + 1, f)))) =
          fun f : Set.Iic t → ℤ =>
            (fun xy : ℤ × ℤ => ENNReal.ofReal (cost β t xy.1 xy.2))
              (f ⟨u, Set.mem_Iic.mpr hu⟩, f ⟨t, Set.mem_Iic.mpr le_rfl⟩) := by
        ext f
        simp only [D', hu, le_rfl, ↓reduceDIte]
      have hmeas_pair_cost : Measurable (fun xy : ℤ × ℤ => ENNReal.ofReal (cost β t xy.1 xy.2)) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
            ((measurable_snd.sub (measurable_fst.max measurable_const)).max measurable_const)))
      rw [hfn, ← lintegral_map hmeas_pair_cost
            ((measurable_pi_apply (⟨u, Set.mem_Iic.mpr hu⟩ : Set.Iic t)).prodMk
              (measurable_pi_apply (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t))),
          Measure.infinitePi_map_eval_prod hne]
      exact cost_twoPt_lintegral t Tw
        (pFun_bounds hε0 hε1 hu).1 (pFun_bounds hε0 hε1 hu).2
        (pFun_bounds hε0 hε1 le_rfl).1 (pFun_bounds hε0 hε1 le_rfl).2
    rw [hlint]
    rcases hcase with rfl | rfl
    · -- Case ε = 0
      have hp_half : ∀ u : ℤ, pFun t l 0 u = 1 / 2 := by
        intro u; simp [pFun]
      simp_rw [hp_half]
      have hconst : (1 - (1 : ℝ) / 2) * (1 / 2) * (β * (Tw : ℝ)) = 1 / 4 * β * (Tw : ℝ) := by ring
      simp_rw [hconst]
      rw [ENNReal.tsum_mul_right]
      have hsum1 : ∑' k : ℕ, ENNReal.ofReal ((1 - q) ^ k * q) = 1 := by
        have hsum : HasSum (fun k : ℕ => (1 - q) ^ k * q) 1 := by
          have h := (hasSum_geometric_of_lt_one (r := 1 - q) (by linarith) (by linarith)).mul_right q
          have hval : (1 - (1 - q))⁻¹ * q = 1 := by
            have : 1 - (1 - q) = q := by ring
            rw [this, inv_mul_cancel₀ hq0.ne']
          rwa [hval] at h
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable,
            hsum.tsum_eq, ENNReal.ofReal_one]
      rw [hsum1, one_mul, ENNReal.toReal_ofReal (by positivity)]
      ring
    · -- Case y = 0
      have hq_eq : q = 1 := by
        dsimp [q]; simp [hd.ne']
      rw [hq_eq]
      have hzero : ∀ k : ℕ, k ≠ 0 →
          ENNReal.ofReal ((1 - 1 : ℝ) ^ k * 1) *
            ENNReal.ofReal ((1 - pFun t l ε (t - (l : ℤ) - ((k + 1 : ℕ) : ℤ))) *
              pFun t l ε t * (β * (Tw : ℝ))) = 0 := by
        intro k hk
        rw [sub_self, zero_pow hk, zero_mul, ENNReal.ofReal_zero, zero_mul]
      rw [tsum_eq_single 0 hzero]
      simp only [pow_zero, mul_one, ENNReal.ofReal_one, one_mul, zero_add, Nat.cast_one]
      have hp_u : pFun t l ε (t - (l : ℤ) - 1) = (1 - ((l : ℝ) + 1) * ε) / 2 := by
        simp only [pFun, le_rfl, ↓reduceIte]
        have hcast : ((t - (t - (l : ℤ) - 1) : ℤ) : ℝ) = (l : ℝ) + 1 := by
          have : t - (t - (l : ℤ) - 1) = (l : ℤ) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast]; ring
      have hp_t : pFun t l ε t = (1 + ((l : ℝ) + 1) * ε) / 2 := by
        have hle : t - (l : ℤ) - 1 ≤ t := by omega
        simp [pFun, hle]
      rw [hp_u, hp_t]
      have hnonneg : 0 ≤ (1 - (1 - ((l : ℝ) + 1) * ε) / 2) *
          ((1 + ((l : ℝ) + 1) * ε) / 2) * (β * (Tw : ℝ)) := by
        have hlε0 : 0 ≤ ((l : ℝ) + 1) * ε := by positivity
        have h1 : 0 ≤ 1 - (1 - ((l : ℝ) + 1) * ε) / 2 := by linarith
        have h2 : 0 ≤ (1 + ((l : ℝ) + 1) * ε) / 2 := by linarith
        have h3 : 0 ≤ β * (Tw : ℝ) := by positivity
        positivity
      rw [ENNReal.toReal_ofReal hnonneg]
      simp only [aR, bR, zero_add, zero_mul, zero_div, div_self hd.ne']
      ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℤ → Ω → ℤ) (ε β d y : ℝ) (Tw l : ℕ) (hβ : 0 ≤ β) (hd : 0 < d) (hy : 0 ≤ y) :
    (∀ (t : ℤ) (Z : Ω → ℕ), Admissible P D ε Tw t → IsGeomTrials P Z (d / (y + d)) →
        IndepFun Z (fun ω (u : Set.Iic t) => D u ω) P →
        ∫ ω, cost β t (D (t - l - Z ω) ω) (D t ω) ∂P ≤
          ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * β * Tw) ∧
    (∀ (T : ℕ) (Z : ℤ → Ω → ℕ), 1 ≤ T →
        (∀ t ∈ Finset.Icc (1 : ℤ) T, Admissible P D ε Tw t) →
        (∀ t ∈ Finset.Icc (1 : ℤ) T, IsGeomTrials P (Z t) (d / (y + d))) →
        (∀ t ∈ Finset.Icc (1 : ℤ) T, IndepFun (Z t) (fun ω (u : Set.Iic t) => D u ω) P) →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (1 : ℤ) T,
            ∫ ω, uncovered t (D (t - l - Z t ω) ω) (D t ω) ∂P ≤
          ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * Tw) ∧
    (∀ t : ℤ, 0 ≤ ε → ((l : ℝ) + 1) * ε ≤ 1 → (ε = 0 ∨ y = 0) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (D' : ℤ → Ω' → ℤ) (Z' : Ω' → ℕ),
        Admissible P' D' ε Tw t ∧ IsGeomTrials P' Z' (d / (y + d)) ∧
        IndepFun Z' (fun ω (u : Set.Iic t) => D' u ω) P' ∧
        ∫ ω, cost β t (D' (t - l - Z' ω) ω) (D' t ω) ∂P' =
          ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * β * Tw) := by
  have hbound : ∀ (β' : ℝ), 0 ≤ β' → ∀ (t : ℤ) (Z : Ω → ℕ),
      Admissible P D ε Tw t → IsGeomTrials P Z (d / (y + d)) →
      IndepFun Z (fun ω (u : Set.Iic t) => D u ω) P →
      ∫ ω, cost β' t (D (t - l - Z ω) ω) (D t ω) ∂P ≤
        ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * β' * Tw := by
    intro β' hβ' t Z hD hZ hind
    let f : ℝ → ℝ := fun x => β' * max x 0
    have hconv : ConvexOn ℝ Set.univ f := by
      have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) :=
        (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
      simpa [f, smul_eq_mul] using hmax.smul hβ'
    have hmono : Monotone f := by
      intro x y hxy
      exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) hβ'
    have hf0 : ∀ x ≤ 0, f x = 0 := by
      intro x hx
      simp [f, max_eq_right hx]
    have hcond := (WarrantyMatch.conditional_bound P D Z f ε d y Tw l t hd hy
      hconv hmono hf0 hD hZ hind).2
    have hmom := (WarrantyMatch.moment_identity P Z d y ε l hd hy hZ).2.2.2.2.2
    rw [hmom] at hcond
    have hfeq : ∀ ω, f (((D t ω - max (D (t - l - Z ω) ω) t : ℤ) : ℝ)) =
        cost β' t (D (t - l - Z ω) ω) (D t ω) := by
      intro ω
      simp only [f, cost, uncovered, Int.cast_max, Int.cast_zero]
    have hfTw : f (Tw : ℝ) = β' * (Tw : ℝ) := by
      simp [f]
    simp_rw [hfeq] at hcond
    rw [hfTw] at hcond
    linarith
  refine ⟨hbound β hβ, ?_, ?_⟩
  · -- Clause 2: Horizon average of uncovered times
    intro T Z hT hD hZ hind
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hterm : ∀ t ∈ Finset.Icc (1 : ℤ) T,
        ∫ ω, uncovered t (D (t - l - Z t ω) ω) (D t ω) ∂P ≤
          ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * (Tw : ℝ) := by
      intro t ht
      have h1 := hbound 1 zero_le_one t (Z t) (hD t ht) (hZ t ht) (hind t ht)
      simpa [cost] using h1
    have hsum := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.Icc (1 : ℤ) T).card : ℝ) = (T : ℝ) := by
      rw [Int.card_Icc]
      have : ((T : ℤ) + 1 - 1).toNat = T := by omega
      rw [this]
    rw [hcard] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp : 1 / (T : ℝ) * ((T : ℝ) * (((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * (Tw : ℝ))) =
        ((1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2) / 4 * (Tw : ℝ) := by
      field_simp [hTpos.ne']
    linarith
  · -- Clause 3: Tightness witness
    intro t hε0 hε1 hcase
    exact tightness_witness ε β d y Tw l t hβ hd hy hε0 hε1 hcase
