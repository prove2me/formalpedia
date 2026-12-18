-- Prove2me | solution 1 for FourierRankQLB.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:06:51.79691+00:00
-- url     : https://prove2.me/submissions/3ea0b9ef-92da-4f89-8c79-7ce432153ded

import Mathlib
import Definitions.hex_db.hex_38.Def_FourierRankQLB_Wr
import Definitions.hex_44.hex_5d.Def_FourierRankQLB_phase
import Theorems.hex_c8.hex_88.Thm_FourierRankQLB_lemma_3_2

open MeasureTheory Filter Matrix Finset
open scoped Topology

open FourierRankQLB

namespace StepApprox

/-- the clipped ramp, `-1` on `(-∞,0]`, `1` on `[1/(k+1), ∞)` -/
noncomputable def ramp (k : ℕ) (u : ℝ) : ℝ := max (-1) (min 1 (2 * ((k : ℝ) + 1) * u - 1))

lemma ramp_continuous (k : ℕ) : Continuous (ramp k) := by
  unfold ramp; fun_prop

lemma abs_ramp_le (k : ℕ) (u : ℝ) : |ramp k u| ≤ 1 := by
  unfold ramp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- a trigonometric polynomial with frequencies `ω j`, `|j| ≤ N` -/
noncomputable def trig (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) (u : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(N : ℤ)) N, c j * Complex.exp (Complex.I * ((ω * j : ℝ) : ℂ) * (u : ℂ))

lemma trig_continuous (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) : Continuous (trig N c ω) := by
  unfold trig; fun_prop

lemma trig_extend {N M : ℕ} (hNM : N ≤ M) {c : ℤ → ℂ} (hc : ∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0)
    (ω u : ℝ) : trig M c ω u = trig N c ω u := by
  unfold trig
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    constructor <;> omega
  · intro j _ hj
    rw [hc j hj, zero_mul]

lemma base (k : ℕ) : ∃ (N : ℕ) (c : ℤ → ℂ), (∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0) ∧
    (∀ u, ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u‖ ≤ 1) ∧
    ∀ u, |u| ≤ (k : ℝ) + 1 →
      ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u - (ramp k u : ℂ)‖ ≤ 2 / ((k : ℝ) + 1) := by
  set T : ℝ := 4 * ((k : ℝ) + 2) with hT
  have hTpos : 0 < T := by positivity
  have : Fact (0 < T) := ⟨hTpos⟩
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  let g : C(AddCircle T, ℂ) :=
    ⟨fun y => ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 y).im)) : ℝ) : ℂ), by
      have h1 : Continuous fun y : AddCircle T => (fourier 1 y).im :=
        Complex.continuous_im.comp (fourier 1).continuous
      exact Complex.continuous_ofReal.comp ((ramp_continuous k).comp
        (continuous_const.mul (Real.continuous_arcsin.comp h1)))⟩
  have hg_norm : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    change ‖((ramp k _ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_ramp_le _ _
  have hg_coe : ∀ u : ℝ, |u| ≤ (k : ℝ) + 1 → g (u : AddCircle T) = (ramp k u : ℂ) := by
    intro u hu
    change ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 (u : AddCircle T)).im)) : ℝ) : ℂ)
      = (ramp k u : ℂ)
    congr 2
    have him : (fourier 1 (u : AddCircle T)).im = Real.sin (2 * Real.pi * u / T) := by
      rw [fourier_coe_apply]
      have : (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (u : ℂ) / (T : ℂ)) =
          ((2 * Real.pi * u / T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hb : |2 * Real.pi * u / T| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      have : |u| ≤ T / 4 := by rw [hT]; linarith
      nlinarith
    rw [abs_le] at hb
    rw [Real.arcsin_sin hb.1 hb.2]
    field_simp
  -- approximate g by a trigonometric polynomial
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨h, hh, hgh⟩ := Metric.mem_closure_iff.1 hmem ε hεpos
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (SetLike.mem_coe.1 hh)
  set N : ℕ := l.support.sup Int.natAbs with hN
  have hsupp : ∀ j, j ∉ Icc (-(N : ℤ)) N → l j = 0 := by
    intro j hj
    by_contra hne
    apply hj
    have : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hne)
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hnorm1 : ‖(1 + (ε : ℂ))‖ = 1 + ε := by
    rw [show (1 + (ε : ℂ)) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : (1 + (ε : ℂ)) ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hnorm1, norm_zero] at this; linarith
  -- the polynomial equals `h / (1 + ε)` on the line
  have htrig : ∀ u : ℝ, trig N (fun j => l j / (1 + ε)) (2 * Real.pi / T) u
      = h (u : AddCircle T) / (1 + ε) := by
    intro u
    rw [← hl]
    simp only [trig, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    have hterm : ∀ j : ℤ, l j / (1 + (ε : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ))
        = l j * (fourier j) (u : AddCircle T) / (1 + ε) := by
      intro j
      rw [fourier_coe_apply]
      have : Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ)
          = 2 * ↑Real.pi * Complex.I * (j : ℂ) * u / T := by
        push_cast; ring
      rw [this]; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset
    · intro j hj
      by_contra hj'
      exact (Finsupp.mem_support_iff.1 hj) (hsupp j hj')
    · intro j _ hj
      rw [Finsupp.notMem_support_iff.1 hj]; simp
  have hh_norm : ∀ y, ‖h y‖ ≤ 1 + ε := by
    intro y
    have h1 : dist (g y) (h y) ≤ dist g h := ContinuousMap.dist_apply_le_dist y
    rw [dist_eq_norm] at h1
    have h2 : ‖h y‖ ≤ ‖g y‖ + ‖g y - h y‖ := by
      calc ‖h y‖ = ‖g y - (g y - h y)‖ := by congr 1; abel
        _ ≤ ‖g y‖ + ‖g y - h y‖ := norm_sub_le _ _
    linarith [hg_norm y]
  refine ⟨N, fun j => l j / (1 + ε), ?_, ?_, ?_⟩
  · intro j hj
    show l j / (1 + (ε : ℂ)) = 0
    rw [hsupp j hj, zero_div]
  · intro u
    rw [htrig u, norm_div, hnorm1, div_le_one (by linarith)]
    exact hh_norm _
  · intro u hu
    rw [htrig u, ← hg_coe u hu]
    have hd : ‖h (u : AddCircle T) - g u‖ < ε := by
      rw [← dist_eq_norm, dist_comm]; exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hgh
    have hgn := hg_norm (u : AddCircle T)
    have key : h (u : AddCircle T) / (1 + ε) - g u = ((h u - g u) - (ε : ℂ) * g u) / (1 + ε) := by
      field_simp
      ring
    rw [key, norm_div, hnorm1, div_le_iff₀ (by linarith)]
    have h3 : ‖h (u : AddCircle T) - g u - (ε : ℂ) * g u‖ ≤ ‖h (u : AddCircle T) - g u‖ + ε * ‖g u‖ := by
      calc _ ≤ ‖h (u : AddCircle T) - g u‖ + ‖(ε : ℂ) * g u‖ := norm_sub_le _ _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
    have h4 : 2 / ((k : ℝ) + 1) = 2 * ε := by rw [hε]; ring
    rw [h4]
    nlinarith


theorem universal : ∃ (c : ℕ → ℤ → ℂ) (ω : ℕ → ℝ),
    (∀ a u, ‖trig a (c a) (ω a) u‖ ≤ 1) ∧
    ∀ u, Tendsto (fun a => trig a (c a) (ω a) u) atTop (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
  choose N c hc hb ha using base
  set ω₀ : ℕ → ℝ := fun k => 2 * Real.pi / (4 * ((k : ℝ) + 2)) with hω₀
  have hconv : ∀ u, Tendsto (fun k => trig (N k) (c k) (ω₀ k) u) atTop
      (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨K, hK⟩ := exists_nat_gt (max |u| (if u ≤ 0 then 0 else 1 / u))
    have hev : ∀ᶠ k in atTop, ‖trig (N k) (c k) (ω₀ k) u - (if u ≤ 0 then (-1 : ℂ) else 1)‖
        ≤ 2 / ((k : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hu : |u| ≤ (k : ℝ) + 1 := by
        have := le_max_left |u| (if u ≤ 0 then 0 else 1 / u); linarith
      have hramp : (ramp k u : ℂ) = (if u ≤ 0 then (-1 : ℂ) else 1) := by
        split_ifs with h0
        · have : ramp k u = -1 := by
            unfold ramp
            have : 2 * ((k : ℝ) + 1) * u - 1 ≤ -1 := by
              nlinarith [(by positivity : (0 : ℝ) ≤ k)]
            rw [max_eq_left]; exact le_trans (min_le_right _ _) this
          rw [this]; push_cast; ring
        · have hpos : 0 < u := lt_of_not_ge h0
          have : ramp k u = 1 := by
            unfold ramp
            have h1u : 1 / u < K := by
              have := lt_of_le_of_lt (le_max_right _ _) hK
              rw [if_neg h0] at this; exact this
            have : 1 ≤ 2 * ((k : ℝ) + 1) * u - 1 := by
              rw [div_lt_iff₀ hpos] at h1u
              nlinarith
            rw [min_eq_left this, max_eq_right (by norm_num)]
          rw [this]; push_cast; ring
      rw [← hramp]
      exact ha k u hu
    have h0 : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev h0
  let κ : ℕ → ℕ := fun a => Nat.findGreatest (fun k => N k ≤ a) a
  have hκ : Tendsto κ atTop atTop := by
    rw [tendsto_atTop]
    intro K
    rw [eventually_atTop]
    exact ⟨max K (N K), fun a ha =>
      Nat.le_findGreatest (le_of_max_le_left ha) (le_of_max_le_right ha)⟩
  have hκN : ∀ a, N 0 ≤ a → N (κ a) ≤ a := fun a ha =>
    Nat.findGreatest_spec (P := fun k => N k ≤ a) (Nat.zero_le a) ha
  refine ⟨fun a => if N (κ a) ≤ a then c (κ a) else 0, fun a => ω₀ (κ a), ?_, ?_⟩
  · intro a u
    by_cases h : N (κ a) ≤ a
    · simp only [h, if_true]
      rw [trig_extend h (hc (κ a))]
      exact hb _ u
    · simp only [h, if_false]
      simp [trig]
  · intro u
    refine Tendsto.congr' ?_ ((hconv u).comp hκ)
    filter_upwards [eventually_ge_atTop (N 0)] with a ha
    have h := hκN a ha
    simp only [Function.comp_apply, h, if_true]
    rw [trig_extend h (hc (κ a))]

end StepApprox

namespace LA1Aux

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

lemma memLp_smul_bdd (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (Ψ : Lp K 2 μ) : MemLp (fun x => g x • Ψ x) 2 μ := by
  refine (Lp.memLp Ψ).of_le (hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ψ)) ?_
  refine ae_of_all _ fun x => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hgb x)

/-- multiplication by a measurable scalar function bounded by one -/
noncomputable def mulLp (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) :
    Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => (memLp_smul_bdd g hg hgb Ψ).toLp _
      map_add' := fun Ψ Φ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (Ψ + Φ)),
          Lp.coeFn_add ((memLp_smul_bdd g hg hgb Ψ).toLp _) ((memLp_smul_bdd g hg hgb Φ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Φ),
          Lp.coeFn_add Ψ Φ] with Q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [h5, Pi.add_apply, smul_add]
      map_smul' := fun c Ψ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (c • Ψ)),
          Lp.coeFn_smul c ((memLp_smul_bdd g hg hgb Ψ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), Lp.coeFn_smul c Ψ] with Q h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        simp only [h4, Pi.smul_apply]
        rw [smul_comm] }
    1 (fun Ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top Ψ)
      apply eLpNorm_mono
      intro Q
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hgb Q))

lemma coeFn_mulLp (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (Ψ : Lp K 2 μ) : (mulLp g hg hgb Ψ : α → K) =ᵐ[μ] fun x => g x • Ψ x := by
  unfold mulLp
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma Lp_coeFn_sum {E : Type*} [NormedAddCommGroup E]
    {p : ENNReal} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, Pi.add_apply, h2]

/-- dominated convergence for multipliers bounded by one -/
lemma tendsto_eLpNorm_mul (p : ℕ → α → ℂ) (hp : ∀ a, Measurable (p a)) (hpb : ∀ a x, ‖p a x‖ ≤ 1)
    (φ : α → ℂ) (hφ : Measurable φ) (hφb : ∀ x, ‖φ x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun a => p a x) atTop (𝓝 (φ x))) (Ψ : Lp K 2 μ) :
    Tendsto (fun a => eLpNorm (fun x => (p a x - φ x) • Ψ x) 2 μ) atTop (𝓝 0) := by
  have hΨm : MemLp (fun x => Ψ x) 2 μ := Lp.memLp Ψ
  have hfin : ∫⁻ x, ‖Ψ x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    have := hΨm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at this
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at this
    intro htop
    rw [htop] at this
    simp at this
  have hF : Tendsto (fun a => ∫⁻ x, ‖(p a x - φ x) • Ψ x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun a x => ‖(p a x - φ x) • Ψ x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => (2 : ENNReal) ^ (2 : ℝ) * ‖Ψ x‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · simpa using this
    · intro a
      have : AEStronglyMeasurable (fun x => (p a x - φ x) • Ψ x) μ :=
        (((hp a).sub hφ).aestronglyMeasurable).smul (Lp.aestronglyMeasurable Ψ)
      exact (this.enorm.pow_const _)
    · intro a
      refine ae_of_all _ fun x => ?_
      simp only
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [enorm_smul]
      gcongr
      calc ‖p a x - φ x‖ₑ ≤ ‖p a x‖ₑ + ‖φ x‖ₑ := enorm_sub_le
        _ ≤ 1 + 1 := by
          gcongr
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hpb a x)
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hφb x)
        _ = 2 := by norm_num
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) hfin
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun a => (p a x - φ x) • Ψ x) atTop (𝓝 ((φ x - φ x) • Ψ x)) :=
        ((hx.sub tendsto_const_nhds).smul tendsto_const_nhds)
      rw [sub_self, zero_smul] at h1
      have h2 := (continuous_enorm.tendsto 0).comp h1
      rw [enorm_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num), h2]
  have h4 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hF
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

end General

section Wspace

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {K : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma Wr_map_le {r r' : ℕ} (L : Lp K 2 ((haarO n).prod ν) →L[ℂ] Lp K 2 ((haarO n).prod ν))
    (hL : ∀ (Ξ : Matrix (Fin n) (Fin n) ℝ) (g : Lp K 2 ν) (f : Lp K 2 ((haarO n).prod ν)),
      Ξ.rank ≤ r → f =ᵐ[(haarO n).prod ν] (fun p => chi Ξ p.1 • g p.2) → L f ∈ Wr n r' ν K) :
    ∀ Ψ ∈ Wr n r ν K, L Ψ ∈ Wr n r' ν K := by
  intro Ψ hΨ
  have h1 : Submodule.span ℂ {f : Lp K 2 ((haarO n).prod ν) |
      ∃ (Ξ : Matrix (Fin n) (Fin n) ℝ) (g : Lp K 2 ν), Ξ.rank ≤ r ∧
        f =ᵐ[(haarO n).prod ν] fun p => chi Ξ p.1 • g p.2} ≤
      (Wr n r' ν K).comap (L : Lp K 2 ((haarO n).prod ν) →ₗ[ℂ] Lp K 2 ((haarO n).prod ν)) := by
    rw [Submodule.span_le]
    rintro f ⟨Ξ, g, hΞ, hf⟩
    exact hL Ξ g f hΞ hf
  have h2 := Submodule.topologicalClosure_minimal _ h1
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
  exact h2 hΨ

/-- multiplication by a unimodular-bounded function of the label alone preserves `W_r` -/
lemma Wr_mul_snd {r : ℕ} (e : Y → ℂ) (he : Measurable e) (heb : ∀ y, ‖e y‖ ≤ 1) :
    ∀ Ψ ∈ Wr n r ν K, mulLp (fun p : Od n × Y => e p.2) (he.comp measurable_snd)
      (fun p => heb p.2) Ψ ∈ Wr n r ν K := by
  refine Wr_map_le _ fun Ξ g f hΞ hf => ?_
  let g' : Lp K 2 ν := mulLp e he heb g
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ξ, g', hΞ, ?_⟩)
  have hg' : ∀ᵐ p ∂(haarO n).prod ν, (g' : Y → K) p.2 = e p.2 • g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (coeFn_mulLp e he heb g)
  filter_upwards [coeFn_mulLp (fun p : Od n × Y => e p.2) (he.comp measurable_snd)
    (fun p => heb p.2) f, hf, hg'] with p h1 h2 h3
  rw [h1, h2, h3, smul_comm]

end Wspace

lemma rank_smul_vecMulVec_le {d : ℕ} (q : Fin d → ℝ) (t : ℝ) : (t • vecMulVec q q).rank ≤ 1 := by
  have : t • vecMulVec q q = vecMulVec (t • q) q := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

lemma trace_vecMulVec_mul {d : ℕ} (q : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (vecMulVec q q * M).trace = q ⬝ᵥ (M *ᵥ q) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma chi_smul_vecMulVec {d : ℕ} (q : Fin d → ℝ) (t : ℝ) (Q : Od d) :
    chi (t • vecMulVec q q) Q = Complex.exp (Complex.I * (t : ℂ) *
      ((q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) : ℝ) : ℂ)) := by
  unfold chi
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul, Matrix.trace_smul,
    trace_vecMulVec_mul, smul_eq_mul]
  push_cast; ring_nf

end LA1Aux


open LA1Aux in
/-- Lemma A.1 (Continuous membership has rank-one growth). The multiplication operator
`(MΨ)(Q, y) = ϕ(Q, y) Ψ(Q, y)`, with `ϕ(Q, y) = (-1)^{1[q(y)ᵀQq(y) ≤ τ(y)]}` as in (95), maps
`W_r(Y, K)` into `W_{r+1}(Y, K)` for every `r`.

Augustino et al., *Near-Optimal Quantum Lower Bounds for Convex Optimization via Fourier Rank*, arXiv:2609.09035, Lemma A.1, p. 49, under the standing assumptions of Appendix A, pp. 48–49.

**Formalization Note.** The standing assumptions are `n ≥ 2`, `(Y, ν)` σ-finite, `K` separable and
`q`, `τ` measurable. The image of `Ψ` is the class `Φ` of the function `ϕ Ψ`. -/
theorem solution {n : ℕ} (hn : 2 ≤ n) {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] {q : Y → Fin n → ℝ} {τ : Y → ℝ} (hq : Measurable q)
    (hτ : Measurable τ) (r : ℕ) (Ψ : Lp K 2 ((haarO n).prod ν)) (hΨ : Ψ ∈ Wr n r ν K) :
    ∃ Φ ∈ Wr n (r + 1) ν K,
      Φ =ᵐ[(haarO n).prod ν] fun p => phase (q p.2) (τ p.2) p.1 • Ψ p := by
  obtain ⟨c, ω, hb, hlim⟩ := StepApprox.universal
  let x : Od n × Y → ℝ := fun p => q p.2 ⬝ᵥ ((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ q p.2)
  have hqi : ∀ i, Measurable fun p : Od n × Y => q p.2 i := fun i =>
    (measurable_pi_apply i).comp (hq.comp measurable_snd)
  have hQij : ∀ i j, Measurable fun p : Od n × Y => (p.1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    intro i j
    have hc : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact hc.measurable.comp measurable_fst
  have hx : Measurable x := by
    simp only [x, dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ => (hqi i).mul
      (Finset.measurable_sum _ fun j _ => (hQij i j).mul (hqi j))
  have hτ2 : Measurable fun p : Od n × Y => τ p.2 := hτ.comp measurable_snd
  let P : ℕ → Od n × Y → ℂ := fun a p => StepApprox.trig a (c a) (ω a) (x p - τ p.2)
  have hPm : ∀ a, Measurable (P a) := fun a =>
    (StepApprox.trig_continuous _ _ _).measurable.comp (hx.sub hτ2)
  have hPb : ∀ a p, ‖P a p‖ ≤ 1 := fun a p => hb a _
  let φ : Od n × Y → ℂ := fun p => phase (q p.2) (τ p.2) p.1
  have hφm : Measurable φ := by
    simp only [φ, phase]
    exact Measurable.ite (measurableSet_le hx hτ2) measurable_const measurable_const
  have hφb : ∀ p, ‖φ p‖ ≤ 1 := fun p => by simp only [φ, phase]; split_ifs <;> simp
  have hPl : ∀ p, Tendsto (fun a => P a p) atTop (𝓝 (φ p)) := by
    intro p
    have h := hlim (x p - τ p.2)
    have he : (if x p - τ p.2 ≤ 0 then (-1 : ℂ) else 1) = φ p := by
      simp only [φ, phase, sub_nonpos, x]
    rw [he] at h; exact h
  have hΓ : ∀ (t : ℝ), ∀ i j, Measurable fun y => (t • vecMulVec (q y) (q y)) i j := by
    intro t i j
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact measurable_const.mul (((measurable_pi_apply i).comp hq).mul
      ((measurable_pi_apply j).comp hq))
  have hrank : ∀ t : ℝ, ∀ᵐ y ∂ν, (t • vecMulVec (q y) (q y)).rank ≤ 1 := fun t =>
    ae_of_all _ fun y => rank_smul_vecMulVec_le _ _
  choose Pop hPop1 hPop2 _ using fun t : ℝ =>
    lemma_3_2 (K := K) ν (fun y => t • vecMulVec (q y) (q y)) (hΓ t) (hrank t)
  let e : ℝ → Y → ℂ := fun t y => Complex.exp (-(Complex.I * (t : ℂ) * (τ y : ℂ)))
  have hem : ∀ t, Measurable (e t) := fun t => by
    simp only [e]
    exact Complex.measurable_exp.comp
      ((measurable_const.mul measurable_const).mul (Complex.measurable_ofReal.comp hτ)).neg
  have heb : ∀ t y, ‖e t y‖ ≤ 1 := fun t y => by
    simp only [e]
    rw [show -(Complex.I * (t : ℂ) * (τ y : ℂ)) = ((-(t * τ y) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  let F : ℕ → Lp K 2 ((haarO n).prod ν) := fun a => ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
    c a j • mulLp (fun p : Od n × Y => e (ω a * j) p.2) ((hem _).comp measurable_snd)
      (fun p => heb _ p.2) (Pop (ω a * j) Ψ)
  have hFmem : ∀ a, F a ∈ Wr n (r + 1) ν K := fun a =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Wr_mul_snd _ (hem _) (heb _) _ (hPop2 _ r Ψ hΨ))
  have hFae : ∀ a, (F a : Od n × Y → K) =ᵐ[(haarO n).prod ν] fun p => P a p • Ψ p := by
    intro a
    have hall : ∀ᵐ p ∂(haarO n).prod ν, ∀ j : ℤ,
        ((c a j • mulLp (fun p : Od n × Y => e (ω a * j) p.2) ((hem _).comp measurable_snd)
          (fun p => heb _ p.2) (Pop (ω a * j) Ψ) : Lp K 2 ((haarO n).prod ν)) :
            Od n × Y → K) p
          = c a j • (e (ω a * j) p.2 •
              (chi ((ω a * j) • vecMulVec (q p.2) (q p.2)) p.1 • Ψ p)) := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [Lp.coeFn_smul (c a j) (mulLp (fun p : Od n × Y => e (ω a * j) p.2)
          ((hem _).comp measurable_snd) (fun p => heb _ p.2) (Pop (ω a * j) Ψ)),
        coeFn_mulLp (fun p : Od n × Y => e (ω a * j) p.2) ((hem _).comp measurable_snd)
          (fun p => heb _ p.2) (Pop (ω a * j) Ψ),
        hPop1 (ω a * j) Ψ] with p h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3]
    filter_upwards [Lp_coeFn_sum (Finset.Icc (-(a : ℤ)) a) (fun j => c a j •
        mulLp (fun p : Od n × Y => e (ω a * j) p.2) ((hem _).comp measurable_snd)
          (fun p => heb _ p.2) (Pop (ω a * j) Ψ)), hall] with p h1 h2
    rw [h1, Finset.sum_apply]
    simp only [h2]
    simp only [P, StepApprox.trig, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, chi_smul_vecMulVec]
    congr 1
    simp only [e, x]
    rw [mul_assoc (c a j), ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hmemφ : MemLp (fun p => φ p • Ψ p) 2 ((haarO n).prod ν) := memLp_smul_bdd φ hφm hφb Ψ
  refine ⟨hmemφ.toLp _, ?_, hmemφ.coeFn_toLp⟩
  have hFt : Tendsto F atTop (𝓝 (hmemφ.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h := tendsto_eLpNorm_mul P hPm hPb φ hφm hφb (ae_of_all _ hPl) Ψ
    refine h.congr' (Eventually.of_forall fun a => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [hFae a, hmemφ.coeFn_toLp] with p h1 h2
    rw [Pi.sub_apply, h1, h2, sub_smul]
  have hcl : IsClosed (Wr n (r + 1) ν K : Set (Lp K 2 ((haarO n).prod ν))) := by
    unfold Wr; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto hFt (Eventually.of_forall hFmem)

