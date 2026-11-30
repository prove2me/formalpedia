-- Prove2me | solution 1 for LPResolvingRM.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T07:25:45.810412+00:00
-- url     : https://prove2.me/submissions/aa4c48ce-8734-4986-a449-76af3fca5769

import Mathlib

open MeasureTheory

private lemma hoeffding_scalar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) ≤ Real.exp (h ^ 2 / 8) := by
  let g : ℝ → ℝ := fun u => 1 - p + p * Real.exp u
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u => by
    dsimp [g]
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · linarith [sub_nonneg.mpr hp1, mul_pos hp_pos (Real.exp_pos u)]
  let φ : ℝ → ℝ := fun u => -p * u + Real.log (g u)
  let q : ℝ → ℝ := fun u => p * Real.exp u / g u
  have hq0 : ∀ u : ℝ, 0 ≤ q u := fun u =>
    div_nonneg (mul_nonneg hp0 (Real.exp_pos u).le) (hg_pos u).le
  have hq1 : ∀ u : ℝ, q u ≤ 1 := fun u => by
    rw [div_le_one (hg_pos u)]
    dsimp [g]; linarith [sub_nonneg.mpr hp1]
  have hg' : ∀ u : ℝ, HasDerivAt g (p * Real.exp u) u := fun u => by
    simpa [g] using (hasDerivAt_const u (1 - p)).fun_add ((Real.hasDerivAt_exp u).const_mul p)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-p + q u) u := fun u => by
    simpa [φ, q] using ((hasDerivAt_id u).const_mul (-p)).fun_add ((hg' u).log (hg_pos u).ne')
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (q u * (1 - q u)) u := fun u => by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hd := hnum.fun_div (hg' u) (hg_pos u).ne'
    have hval : ((p * Real.exp u) * g u - (p * Real.exp u) * (p * Real.exp u)) / (g u) ^ 2 =
        q u * (1 - q u) := by
      dsimp [q]; field_simp [(hg_pos u).ne']
    rwa [hval] at hd
  let dφ : ℝ → ℝ := fun u => -p + q u
  have hdφ_deriv : ∀ u : ℝ, HasDerivAt dφ (q u * (1 - q u)) u := fun u => by
    have h0 := (hasDerivAt_const u (-p)).fun_add (hq_deriv u)
    simpa [dφ] using h0
  let ψ : ℝ → ℝ := fun u => u ^ 2 / 8 - φ u
  let dψ : ℝ → ℝ := fun u => u / 4 - dφ u
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (dψ u) u := fun u => by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa [sq, two_mul] using (hasDerivAt_id u).fun_mul (hasDerivAt_id u)
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u := by
      simpa [show 2 * u / 8 = u / 4 by ring] using hp2.div_const 8
    exact h1.fun_sub (hφ_deriv u)
  have hdψ_deriv : ∀ u : ℝ, HasDerivAt dψ (1 / 4 - q u * (1 - q u)) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const 4
    exact h1.fun_sub (hdφ_deriv u)
  have hdψ_mono : Monotone dψ :=
    monotone_of_deriv_nonneg (fun u => (hdψ_deriv u).differentiableAt) fun u => by
      rw [(hdψ_deriv u).deriv]
      have hsq : 0 ≤ (q u - 1 / 2) ^ 2 := sq_nonneg _
      linarith
  have hdψ0 : dψ 0 = 0 := by dsimp [dψ, dφ, q, g]; norm_num
  have hψ0 : ψ 0 = 0 := by dsimp [ψ, φ, g]; norm_num
  have hψ_nonneg : 0 ≤ ψ h := by
    rcases le_total 0 h with hh | hh
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => by
            rw [(hψ_deriv u).deriv, ← hdψ0]
            exact hdψ_mono (show 0 ≤ u from interior_subset hu)
      rw [← hψ0]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => by
            have hu0 : u ≤ 0 := Set.mem_Iic.mp (interior_subset hu)
            rw [(hψ_deriv u).deriv, ← hdψ0]
            exact hdψ_mono hu0
      rw [← hψ0]
      exact hanti (Set.mem_Iic.mpr hh) (Set.mem_Iic.mpr le_rfl) hh
  have hexp_eq : (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) = Real.exp (φ h) := by
    dsimp [φ]
    rw [Real.exp_add, Real.exp_log (hg_pos h)]
    dsimp [g]
    have hmul1 : (1 - p) * h = -p * h + h := by ring
    rw [hmul1, Real.exp_add]; ring
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr (sub_nonneg.mp hψ_nonneg)

private noncomputable def hoeffA (lam L U : ℝ) : ℝ :=
  if L < U then (U * Real.exp (lam * L) - L * Real.exp (lam * U)) / (U - L) else 1

private noncomputable def hoeffB (lam L U : ℝ) : ℝ :=
  if L < U then (Real.exp (lam * U) - Real.exp (lam * L)) / (U - L) else 0

private lemma exp_le_linear_hoeffding {lam L U x : ℝ}
    (hL0 : L ≤ 0) (h0U : 0 ≤ U) (hLx : L ≤ x) (hxU : x ≤ U) :
    Real.exp (lam * x) ≤ hoeffA lam L U + hoeffB lam L U * x := by
  by_cases hLU : L < U
  · have hpos : 0 < U - L := sub_pos.mpr hLU
    let w₁ : ℝ := (U - x) / (U - L)
    let w₂ : ℝ := (x - L) / (U - L)
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hxU) hpos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hLx) hpos.le
    have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hpos.ne']; ring
    have hcomb : w₁ * (lam * L) + w₂ * (lam * U) = lam * x := by
      dsimp [w₁, w₂]; field_simp [hpos.ne']; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (lam * L)) (Set.mem_univ (lam * U)) hw₁ hw₂ hsum
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    have hrhs : w₁ * Real.exp (lam * L) + w₂ * Real.exp (lam * U) =
        hoeffA lam L U + hoeffB lam L U * x := by
      dsimp [w₁, w₂, hoeffA, hoeffB]
      rw [if_pos hLU, if_pos hLU]
      field_simp [hpos.ne']; ring
    linarith
  · have hx0 : x = 0 := by linarith
    rw [hx0, mul_zero, Real.exp_zero, hoeffA, hoeffB, if_neg hLU, if_neg hLU]
    norm_num

private lemma hoeffA_le {lam L U : ℝ} (hL0 : L ≤ 0) (h0U : 0 ≤ U) :
    hoeffA lam L U ≤ Real.exp (lam ^ 2 * (U - L) ^ 2 / 8) := by
  by_cases hLU : L < U
  · have hpos : 0 < U - L := sub_pos.mpr hLU
    let p : ℝ := -L / (U - L)
    have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr hL0) hpos.le
    have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hpos]; linarith
    have hs := hoeffding_scalar p hp0 hp1 (lam * (U - L))
    have hA_eq : hoeffA lam L U = (1 - p) * Real.exp (-p * (lam * (U - L))) +
        p * Real.exp ((1 - p) * (lam * (U - L))) := by
      have h1p : 1 - p = U / (U - L) := by dsimp [p]; field_simp [hpos.ne']; ring
      have he1 : -p * (lam * (U - L)) = lam * L := by dsimp [p]; field_simp [hpos.ne']
      have he2 : (1 - p) * (lam * (U - L)) = lam * U := by rw [h1p]; field_simp [hpos.ne']
      rw [he1, he2, h1p, hoeffA, if_pos hLU]
      ring
    rw [hA_eq]
    have hsq : (lam * (U - L)) ^ 2 / 8 = lam ^ 2 * (U - L) ^ 2 / 8 := by ring
    rwa [hsq] at hs
  · rw [hoeffA, if_neg hLU]
    exact Real.one_le_exp (by positivity)

private lemma abs_hoeffB_le {lam L U K : ℝ} (hlam : 0 < lam) (hUK : |U| ≤ K) :
    |hoeffB lam L U| ≤ lam * Real.exp (lam * K) := by
  by_cases hLU : L < U
  · rw [hoeffB, if_pos hLU]
    have hmvt := exists_hasDerivAt_eq_slope (fun u => Real.exp (lam * u))
      (fun u => lam * Real.exp (lam * u)) hLU
      (fun u _ => (HasDerivAt.continuousAt (by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul lam).exp)).continuousWithinAt)
      (fun u _ => by simpa [mul_comm] using ((hasDerivAt_id u).const_mul lam).exp)
    rcases hmvt with ⟨ξ, ⟨_, hξU⟩, hslope⟩
    rw [← hslope]
    have hξK : ξ ≤ K := by
      have hU_le : U ≤ K := (le_abs_self U).trans hUK
      linarith
    have h_abs : |lam * Real.exp (lam * ξ)| = lam * Real.exp (lam * ξ) :=
      abs_of_pos (mul_pos hlam (Real.exp_pos _))
    rw [h_abs]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξK hlam.le))
      hlam.le
  · rw [hoeffB, if_neg hLU, abs_zero]
    exact mul_nonneg hlam.le (Real.exp_pos _).le

private lemma measurable_hoeffB {Ω : Type*} {m0 : MeasurableSpace Ω} (lam : ℝ)
    {Lo Up : Ω → ℝ} (hLo : StronglyMeasurable[m0] Lo) (hUp : StronglyMeasurable[m0] Up) :
    StronglyMeasurable[m0] (fun ω => hoeffB lam (Lo ω) (Up ω)) := by
  have h1 : StronglyMeasurable[m0] (fun ω => Real.exp (lam * Up ω) - Real.exp (lam * Lo ω)) :=
    (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul hUp)).sub
      (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul hLo))
  have h2 : StronglyMeasurable[m0] (fun ω => Up ω - Lo ω) := hUp.sub hLo
  have hdiv : StronglyMeasurable[m0]
      (fun ω => (Real.exp (lam * Up ω) - Real.exp (lam * Lo ω)) / (Up ω - Lo ω)) := h1.div h2
  have hset : MeasurableSet[m0] {ω | Lo ω < Up ω} :=
    measurableSet_lt hLo.measurable hUp.measurable
  exact StronglyMeasurable.ite hset hdiv stronglyMeasurable_const

private lemma ae_Lo_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X Lo : ℕ → Ω → ℝ) (T : ℕ)
    (hint : ∀ t ∈ Finset.Icc 1 T, Integrable (X t) μ)
    (hmart : ∀ t ∈ Finset.Icc 1 T, μ[X t | ℱ (t - 1)] =ᵐ[μ] 0)
    (hLo : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (Lo t))
    (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, Lo t ω ≤ X t ω) :
    ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, Lo t ω ≤ 0 := by
  intro t ht
  have hmeas_Lo : Measurable[ℱ (t - 1)] (Lo t) := (hLo t ht).measurable
  have hzero_K : ∀ K : ℕ, μ {ω | Lo t ω ≤ K ∧ 0 < Lo t ω} = 0 := fun K => by
    let S : Set Ω := {ω | Lo t ω ≤ K ∧ 0 < Lo t ω}
    have hS_F : MeasurableSet[ℱ (t - 1)] S :=
      (measurableSet_le hmeas_Lo measurable_const).inter
        (measurableSet_lt measurable_const hmeas_Lo)
    have hS_mΩ : MeasurableSet S := ℱ.le (t - 1) S hS_F
    have hint_X : Integrable (X t) μ := hint t ht
    have hset_X : ∫ ω, S.indicator (X t) ω ∂μ = 0 := by
      rw [integral_indicator hS_mΩ]
      have hce := setIntegral_condExp (ℱ.le (t - 1)) hint_X hS_F
      have hce0 : ∫ ω in S, (μ[X t | ℱ (t - 1)]) ω ∂μ = 0 := by
        rw [setIntegral_congr_ae hS_mΩ (by filter_upwards [hmart t ht] with ω hω _; exact hω)]
        simp
      linarith
    have hint_ind_Lo : Integrable (S.indicator (Lo t)) μ := by
      refine Integrable.of_bound (((hLo t ht).indicator hS_F).mono (ℱ.le (t - 1))).aestronglyMeasurable
        (K : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos hω.2]
        exact hω.1
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact Nat.cast_nonneg K
    have hint_ind_X : Integrable (S.indicator (X t)) μ := hint_X.indicator hS_mΩ
    have hle_ind : S.indicator (Lo t) ≤ᵐ[μ] S.indicator (X t) := by
      filter_upwards [hbdd t ht] with ω hω
      by_cases hSω : ω ∈ S
      · simp [Set.indicator_of_mem hSω, hω]
      · simp [Set.indicator_of_notMem hSω]
    have hnonneg_ind : 0 ≤ᵐ[μ] S.indicator (Lo t) := Filter.Eventually.of_forall fun ω => by
      by_cases hSω : ω ∈ S
      · simp [Set.indicator_of_mem hSω, hSω.2.le]
      · simp [Set.indicator_of_notMem hSω]
    have hint_nonpos : ∫ ω, S.indicator (Lo t) ω ∂μ ≤ 0 := by
      calc ∫ ω, S.indicator (Lo t) ω ∂μ
          ≤ ∫ ω, S.indicator (X t) ω ∂μ := integral_mono_ae hint_ind_Lo hint_ind_X hle_ind
        _ = 0 := hset_X
    have hint_eq0 : ∫ ω, S.indicator (Lo t) ω ∂μ = 0 :=
      le_antisymm hint_nonpos (integral_nonneg_of_ae hnonneg_ind)
    have hae0 : S.indicator (Lo t) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ind hint_ind_Lo).mp hint_eq0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae0] with ω hω hmem
    have hval : S.indicator (Lo t) ω = 0 := hω
    have hmem' : ω ∈ S := hmem
    rw [Set.indicator_of_mem hmem'] at hval
    exact hmem.2.ne' hval
  have hUnion : μ (⋃ K : ℕ, {ω | Lo t ω ≤ K ∧ 0 < Lo t ω}) = 0 :=
    measure_iUnion_null hzero_K
  have hsub : {ω | 0 < Lo t ω} ⊆ ⋃ K : ℕ, {ω | Lo t ω ≤ K ∧ 0 < Lo t ω} := by
    intro ω hω
    obtain ⟨K, hK⟩ := exists_nat_ge (Lo t ω)
    exact Set.mem_iUnion.mpr ⟨K, hK, hω⟩
  have hnull : μ {ω | ¬ (Lo t ω ≤ 0)} = 0 := by
    have heq : {ω | ¬ (Lo t ω ≤ 0)} = {ω | 0 < Lo t ω} := by ext ω; simp
    rw [heq]
    exact measure_mono_null hsub hUnion
  exact ae_iff.mpr hnull

private lemma one_sided_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X Lo Up : ℕ → Ω → ℝ) (T : ℕ)
    (hadapt : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (hint : ∀ t ∈ Finset.Icc 1 T, Integrable (X t) μ)
    (hmart : ∀ t ∈ Finset.Icc 1 T, μ[X t | ℱ (t - 1)] =ᵐ[μ] 0)
    (hLo : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (Lo t))
    (hUp : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (Up t))
    (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, Lo t ω ≤ X t ω ∧ X t ω ≤ Up t ω)
    (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    μ.real {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, X s ω ∧
        ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} ≤
      Real.exp (-(2 * b ^ 2 / c ^ 2)) := by
  have hLo0 : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, Lo t ω ≤ 0 :=
    ae_Lo_nonpos ℱ X Lo T hint hmart hLo fun t ht => (hbdd t ht).mono fun _ h => h.1
  have hUp0 : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, 0 ≤ Up t ω := by
    have hneg_Lo := ae_Lo_nonpos ℱ (fun t ω => -X t ω) (fun t ω => -Up t ω) T
      (fun t ht => (hint t ht).neg)
      (fun t ht => by
        have hce : μ[fun ω => -X t ω | ℱ (t - 1)] = μ[-X t | ℱ (t - 1)] := rfl
        filter_upwards [condExp_neg (X t) (ℱ (t - 1)), hmart t ht] with ω h1 h2
        rw [hce, h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero])
      (fun t ht => (hUp t ht).neg)
      (fun t ht => (hbdd t ht).mono fun _ h => neg_le_neg h.2)
    intro t ht
    filter_upwards [hneg_Lo t ht] with ω hω
    exact neg_nonpos.mp hω
  let lam : ℝ := 4 * b / c ^ 2
  have hlam : 0 < lam := div_pos (mul_pos (by norm_num) hb) (sq_pos_of_pos hc)
  let S : ℕ → Ω → ℝ := fun k ω => ∑ s ∈ Finset.Icc 1 k, X s ω
  let V : ℕ → Ω → ℝ := fun k ω => ∑ s ∈ Finset.Icc 1 k, (Up s ω - Lo s ω) ^ 2
  let M : ℕ → Ω → ℝ := fun k ω => Real.exp (lam * S k ω - (lam ^ 2 / 8) * V k ω)
  have hS_smeas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (S k) := fun k hk => by
    change StronglyMeasurable[ℱ k] (fun ω => ∑ s ∈ Finset.Icc 1 k, X s ω)
    exact Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 k) fun s hs =>
      (hadapt s (Finset.Icc_subset_Icc_right hk hs)).mono (ℱ.mono (Finset.mem_Icc.mp hs).2)
  have hV_smeas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (V k) := fun k hk => by
    change StronglyMeasurable[ℱ k] (fun ω => ∑ s ∈ Finset.Icc 1 k, (Up s ω - Lo s ω) ^ 2)
    exact Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 k) fun s hs =>
      (((hUp s (Finset.Icc_subset_Icc_right hk hs)).sub
        (hLo s (Finset.Icc_subset_Icc_right hk hs))).pow 2).mono
        (ℱ.mono (le_trans (Nat.sub_le s 1) (Finset.mem_Icc.mp hs).2))
  have hM_smeas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (M k) := fun k hk =>
    Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (hS_smeas k hk)).sub
        (stronglyMeasurable_const.mul (hV_smeas k hk)))
  have hstep_lint : ∀ k < T, ∀ A : Set Ω, MeasurableSet[ℱ k] A →
      ∫⁻ ω in A, ENNReal.ofReal (M (k + 1) ω) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (M k ω) ∂μ := by
    intro k hk A hA
    have hk1T : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    have hM_succ : ∀ ω, M (k + 1) ω = M k ω *
        Real.exp (-(lam ^ 2 / 8) * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2) *
        Real.exp (lam * X (k + 1) ω) := fun ω => by
      have hS_eq : S (k + 1) ω = X (k + 1) ω + S k ω := by
        dsimp [S]; rw [hIcc, Finset.sum_insert hnot]
      have hV_eq : V (k + 1) ω = (Up (k + 1) ω - Lo (k + 1) ω) ^ 2 + V k ω := by
        dsimp [V]; rw [hIcc, Finset.sum_insert hnot]
      dsimp [M]
      rw [hS_eq, hV_eq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hstep_K : ∀ K : ℕ,
        let B : Set Ω := A ∩ {ω | M k ω ≤ K ∧ |Lo (k + 1) ω| ≤ K ∧ |Up (k + 1) ω| ≤ K}
        ∫⁻ ω in B, ENNReal.ofReal (M (k + 1) ω) ∂μ ≤
          ∫⁻ ω in B, ENNReal.ofReal (M k ω) ∂μ := fun K => by
      intro B
      have hLo_k : StronglyMeasurable[ℱ k] (Lo (k + 1)) := by
        simpa [Nat.add_sub_cancel] using hLo (k + 1) hk1T
      have hUp_k : StronglyMeasurable[ℱ k] (Up (k + 1)) := by
        simpa [Nat.add_sub_cancel] using hUp (k + 1) hk1T
      have hB_F : MeasurableSet[ℱ k] B :=
        hA.inter ((measurableSet_le (hM_smeas k hk.le).measurable measurable_const).inter
          ((measurableSet_le (continuous_abs.measurable.comp hLo_k.measurable) measurable_const).inter
            (measurableSet_le (continuous_abs.measurable.comp hUp_k.measurable) measurable_const)))
      have hB_mΩ : MeasurableSet B := ℱ.le k B hB_F
      let D : Ω → ℝ := fun ω => Real.exp (-(lam ^ 2 / 8) * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2)
      let G : Ω → ℝ := fun ω => M k ω * D ω
      let W : Ω → ℝ := B.indicator (fun ω => G ω * hoeffB lam (Lo (k + 1) ω) (Up (k + 1) ω))
      let C : Ω → ℝ := B.indicator (fun ω => G ω * hoeffA lam (Lo (k + 1) ω) (Up (k + 1) ω))
      have hD_smeas : StronglyMeasurable[ℱ k] D :=
        Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.mul ((hUp_k.sub hLo_k).pow 2))
      have hG_smeas : StronglyMeasurable[ℱ k] G := (hM_smeas k hk.le).mul hD_smeas
      have hD_le1 : ∀ ω, D ω ≤ 1 := fun ω =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
      have hG_pos : ∀ ω, 0 < G ω := fun ω => mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hW_smeas : StronglyMeasurable[ℱ k] W :=
        (hG_smeas.mul (measurable_hoeffB lam hLo_k hUp_k)).indicator hB_F
      have hW_bound : ∀ ω, ‖W ω‖ ≤ (K : ℝ) * (lam * Real.exp (lam * K)) := fun ω => by
        by_cases hω : ω ∈ B
        · simp only [W, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul, abs_of_pos (hG_pos ω)]
          have hG_le : G ω ≤ K :=
            (mul_le_of_le_one_right (Real.exp_pos _).le (hD_le1 ω)).trans hω.2.1
          have hB_le : |hoeffB lam (Lo (k + 1) ω) (Up (k + 1) ω)| ≤ lam * Real.exp (lam * K) :=
            abs_hoeffB_le hlam hω.2.2.2
          exact mul_le_mul hG_le hB_le (abs_nonneg _) (Nat.cast_nonneg K)
        · simp only [W, Set.indicator_of_notMem hω, norm_zero]
          exact mul_nonneg (Nat.cast_nonneg K) (mul_nonneg hlam.le (Real.exp_pos _).le)
      have hint_X1 : Integrable (X (k + 1)) μ := hint (k + 1) hk1T
      have hWX_int : Integrable (W * X (k + 1)) μ :=
        hint_X1.bdd_mul (hW_smeas.mono (ℱ.le k)).aestronglyMeasurable
          (Filter.Eventually.of_forall hW_bound)
      have hce_WX : μ[W * X (k + 1) | ℱ k] =ᵐ[μ] W * μ[X (k + 1) | ℱ k] :=
        condExp_mul_of_stronglyMeasurable_left hW_smeas hWX_int hint_X1
      have hmart_k : μ[X (k + 1) | ℱ k] =ᵐ[μ] 0 := by
        simpa [Nat.add_sub_cancel] using hmart (k + 1) hk1T
      have hint_WX0 : ∫ ω, W ω * X (k + 1) ω ∂μ = 0 := by
        calc ∫ ω, W ω * X (k + 1) ω ∂μ
            = ∫ ω, (μ[W * X (k + 1) | ℱ k]) ω ∂μ := (integral_condExp (ℱ.le k)).symm
          _ = ∫ ω, W ω * (μ[X (k + 1) | ℱ k]) ω ∂μ := integral_congr_ae hce_WX
          _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by
              filter_upwards [hmart_k] with ω hω; rw [hω, Pi.zero_apply, mul_zero])
          _ = 0 := by simp
      have hC_le_M : ∀ᵐ ω ∂μ, C ω ≤ B.indicator (M k) ω := by
        filter_upwards [hLo0 (k + 1) hk1T, hUp0 (k + 1) hk1T] with ω hL0 h0U
        by_cases hω : ω ∈ B
        · simp only [C, Set.indicator_of_mem hω, G, D]
          have hA := hoeffA_le (lam := lam) hL0 h0U
          calc M k ω * Real.exp (-(lam ^ 2 / 8) * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2) *
                hoeffA lam (Lo (k + 1) ω) (Up (k + 1) ω)
              ≤ M k ω * Real.exp (-(lam ^ 2 / 8) * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2) *
                Real.exp (lam ^ 2 * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2 / 8) :=
                  mul_le_mul_of_nonneg_left hA (hG_pos ω).le
            _ = M k ω := by
                  rw [mul_assoc, ← Real.exp_add]
                  have hz : -(lam ^ 2 / 8) * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2 +
                      lam ^ 2 * (Up (k + 1) ω - Lo (k + 1) ω) ^ 2 / 8 = 0 := by ring
                  rw [hz, Real.exp_zero, mul_one]
        · simp [C, Set.indicator_of_notMem hω]
      have hBMk_int : Integrable (B.indicator (M k)) μ := by
        refine Integrable.of_bound (((hM_smeas k hk.le).indicator hB_F).mono (ℱ.le k)).aestronglyMeasurable
          (K : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hω.2.1
        · rw [Set.indicator_of_notMem hω, norm_zero]
          exact Nat.cast_nonneg K
      have hBMk1_int : Integrable (B.indicator (M (k + 1))) μ := by
        refine Integrable.of_bound
          (((hM_smeas (k + 1) hk).indicator (ℱ.mono (Nat.le_succ k) B hB_F)).mono
            (ℱ.le (k + 1))).aestronglyMeasurable
          ((K : ℝ) * Real.exp (lam * K)) ?_
        filter_upwards [hbdd (k + 1) hk1T] with ω hω
        by_cases hBω : ω ∈ B
        · rw [Set.indicator_of_mem hBω, Real.norm_eq_abs, hM_succ ω,
            abs_of_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))]
          have hX_le_K : X (k + 1) ω ≤ K := hω.2.trans ((le_abs_self _).trans hBω.2.2.2)
          have hG_le : G ω ≤ K :=
            (mul_le_of_le_one_right (Real.exp_pos _).le (hD_le1 ω)).trans hBω.2.1
          exact mul_le_mul hG_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX_le_K hlam.le))
            (Real.exp_pos _).le (Nat.cast_nonneg K)
        · rw [Set.indicator_of_notMem hBω, norm_zero]
          exact mul_nonneg (Nat.cast_nonneg K) (Real.exp_pos _).le
      have hC_int : Integrable C μ := by
        have hC_smeas : StronglyMeasurable[ℱ k] C :=
          (hG_smeas.mul (by
            have h1 : StronglyMeasurable[ℱ k] (fun ω => Up (k + 1) ω * Real.exp (lam * Lo (k + 1) ω) -
                Lo (k + 1) ω * Real.exp (lam * Up (k + 1) ω)) :=
              (hUp_k.mul (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul hLo_k))).sub
                (hLo_k.mul (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul hUp_k)))
            have hset : MeasurableSet[ℱ k] {ω | Lo (k + 1) ω < Up (k + 1) ω} :=
              measurableSet_lt hLo_k.measurable hUp_k.measurable
            exact StronglyMeasurable.ite hset (h1.div (hUp_k.sub hLo_k)) stronglyMeasurable_const)).indicator hB_F
        have hC_nonneg : ∀ᵐ ω ∂μ, 0 ≤ C ω := by
          filter_upwards [hLo0 (k + 1) hk1T, hUp0 (k + 1) hk1T] with ω hL0 h0U
          by_cases hBω : ω ∈ B
          · simp only [C, Set.indicator_of_mem hBω, hoeffA]
            split_ifs with hLU
            · exact mul_nonneg (hG_pos ω).le (div_nonneg (sub_nonneg.mpr (by
                have h1 : Lo (k + 1) ω * Real.exp (lam * Up (k + 1) ω) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg hL0 (Real.exp_pos _).le
                have h2 : 0 ≤ Up (k + 1) ω * Real.exp (lam * Lo (k + 1) ω) :=
                  mul_nonneg h0U (Real.exp_pos _).le
                linarith)) (sub_pos.mpr hLU).le)
            · exact mul_nonneg (hG_pos ω).le zero_le_one
          · simp [C, Set.indicator_of_notMem hBω]
        refine Integrable.mono hBMk_int (hC_smeas.mono (ℱ.le k)).aestronglyMeasurable ?_
        filter_upwards [hC_le_M, hC_nonneg] with ω h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg h2, Real.norm_eq_abs]
        exact h1.trans (le_abs_self _)
      have hpoint : B.indicator (M (k + 1)) ≤ᵐ[μ] C + W * X (k + 1) := by
        filter_upwards [hbdd (k + 1) hk1T, hLo0 (k + 1) hk1T, hUp0 (k + 1) hk1T] with ω hX hL0 h0U
        by_cases hBω : ω ∈ B
        · simp only [Pi.add_apply, Pi.mul_apply, C, W, Set.indicator_of_mem hBω]
          rw [hM_succ ω]
          have hlin := exp_le_linear_hoeffding (lam := lam) hL0 h0U hX.1 hX.2
          have hmul := mul_le_mul_of_nonneg_left hlin (hG_pos ω).le
          linarith
        · simp [C, W, Set.indicator_of_notMem hBω]
      have hint_ineq : ∫ ω, B.indicator (M (k + 1)) ω ∂μ ≤ ∫ ω, B.indicator (M k) ω ∂μ := by
        calc ∫ ω, B.indicator (M (k + 1)) ω ∂μ
            ≤ ∫ ω, (C + W * X (k + 1)) ω ∂μ := integral_mono_ae hBMk1_int (hC_int.add hWX_int) hpoint
          _ = ∫ ω, C ω ∂μ + ∫ ω, W ω * X (k + 1) ω ∂μ := integral_add hC_int hWX_int
          _ = ∫ ω, C ω ∂μ := by rw [hint_WX0, add_zero]
          _ ≤ ∫ ω, B.indicator (M k) ω ∂μ := integral_mono_ae hC_int hBMk_int hC_le_M
      have hlint1 : ∫⁻ ω in B, ENNReal.ofReal (M (k + 1) ω) ∂μ =
          ENNReal.ofReal (∫ ω, B.indicator (M (k + 1)) ω ∂μ) := by
        rw [← lintegral_indicator hB_mΩ]
        have hcongr : (fun ω => B.indicator (fun ω => ENNReal.ofReal (M (k + 1) ω)) ω) =
            fun ω => ENNReal.ofReal (B.indicator (M (k + 1)) ω) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp [Set.indicator_of_mem hω]
          · simp [Set.indicator_of_notMem hω]
        rw [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hBMk1_int (Filter.Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
          · rw [Set.indicator_of_notMem hω]; exact le_rfl)).symm
      have hlint2 : ∫⁻ ω in B, ENNReal.ofReal (M k ω) ∂μ =
          ENNReal.ofReal (∫ ω, B.indicator (M k) ω ∂μ) := by
        rw [← lintegral_indicator hB_mΩ]
        have hcongr : (fun ω => B.indicator (fun ω => ENNReal.ofReal (M k ω)) ω) =
            fun ω => ENNReal.ofReal (B.indicator (M k) ω) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp [Set.indicator_of_mem hω]
          · simp [Set.indicator_of_notMem hω]
        rw [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hBMk_int (Filter.Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
          · rw [Set.indicator_of_notMem hω]; exact le_rfl)).symm
      rw [hlint1, hlint2]
      exact ENNReal.ofReal_le_ofReal hint_ineq
    let Bseq : ℕ → Set Ω := fun K =>
      A ∩ {ω | M k ω ≤ K ∧ |Lo (k + 1) ω| ≤ K ∧ |Up (k + 1) ω| ≤ K}
    have hB_mΩ : ∀ K, MeasurableSet (Bseq K) := fun K => by
      have hLo_k : StronglyMeasurable[ℱ k] (Lo (k + 1)) := by
        simpa [Nat.add_sub_cancel] using hLo (k + 1) hk1T
      have hUp_k : StronglyMeasurable[ℱ k] (Up (k + 1)) := by
        simpa [Nat.add_sub_cancel] using hUp (k + 1) hk1T
      exact ℱ.le k _ (hA.inter ((measurableSet_le (hM_smeas k hk.le).measurable measurable_const).inter
        ((measurableSet_le (continuous_abs.measurable.comp hLo_k.measurable) measurable_const).inter
          (measurableSet_le (continuous_abs.measurable.comp hUp_k.measurable) measurable_const))))
    have hmono_B : Monotone Bseq := fun K₁ K₂ h12 ω hω =>
      ⟨hω.1, hω.2.1.trans (Nat.cast_le.mpr h12), hω.2.2.1.trans (Nat.cast_le.mpr h12),
        hω.2.2.2.trans (Nat.cast_le.mpr h12)⟩
    have hUnion_B : ⋃ K : ℕ, Bseq K = A := by
      ext ω
      simp only [Set.mem_iUnion, Bseq, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨K, hAω, _⟩; exact hAω
      · intro hAω
        obtain ⟨K1, hK1⟩ := exists_nat_ge (M k ω)
        obtain ⟨K2, hK2⟩ := exists_nat_ge |Lo (k + 1) ω|
        obtain ⟨K3, hK3⟩ := exists_nat_ge |Up (k + 1) ω|
        refine ⟨max K1 (max K2 K3), hAω, ?_, ?_, ?_⟩
        · exact hK1.trans (Nat.cast_le.mpr (le_max_left _ _))
        · exact hK2.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
        · exact hK3.trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    let f₁ : ℕ → Ω → ENNReal := fun K => (Bseq K).indicator (fun ω => ENNReal.ofReal (M (k + 1) ω))
    have hf₁_meas : ∀ K, Measurable (f₁ K) := fun K =>
      (ENNReal.continuous_ofReal.measurable.comp
        ((hM_smeas (k + 1) hk).mono (ℱ.le (k + 1))).measurable).indicator (hB_mΩ K)
    have hf₁_mono : Monotone f₁ := fun K₁ K₂ h12 ω => by
      dsimp [f₁]
      by_cases hω : ω ∈ Bseq K₁
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmono_B h12 hω)]
      · rw [Set.indicator_of_notMem hω]; exact zero_le
    have hf₁_sup : (fun ω => ⨆ K, f₁ K ω) = A.indicator (fun ω => ENNReal.ofReal (M (k + 1) ω)) := by
      ext ω
      by_cases hω : ω ∈ A
      · have hmem : ω ∈ ⋃ K, Bseq K := hUnion_B ▸ hω
        rcases Set.mem_iUnion.mp hmem with ⟨K0, hK0⟩
        rw [Set.indicator_of_mem hω]
        refine le_antisymm (iSup_le fun K => by
          by_cases hK : ω ∈ Bseq K
          · simp [f₁, Set.indicator_of_mem hK]
          · simp [f₁, Set.indicator_of_notMem hK]) ?_
        calc ENNReal.ofReal (M (k + 1) ω) = f₁ K0 ω := by simp [f₁, Set.indicator_of_mem hK0]
          _ ≤ ⨆ K, f₁ K ω := le_iSup (fun K => f₁ K ω) K0
      · rw [Set.indicator_of_notMem hω]
        refine le_antisymm (iSup_le fun K => by
          have hnot : ω ∉ Bseq K := fun h => hω h.1
          simp [f₁, Set.indicator_of_notMem hnot]) zero_le
    have hA_mΩ : MeasurableSet A := ℱ.le k A hA
    rw [← lintegral_indicator hA_mΩ, ← hf₁_sup, lintegral_iSup hf₁_meas hf₁_mono]
    refine iSup_le fun K => ?_
    calc ∫⁻ ω, f₁ K ω ∂μ = ∫⁻ ω in Bseq K, ENNReal.ofReal (M (k + 1) ω) ∂μ :=
          lintegral_indicator (hB_mΩ K) _
      _ ≤ ∫⁻ ω in Bseq K, ENNReal.ofReal (M k ω) ∂μ := hstep_K K
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (M k ω) ∂μ := lintegral_mono_set Set.inter_subset_left
  let E : ℕ → Set Ω := fun t => {ω | b ≤ S t ω ∧ V t ω ≤ c ^ 2}
  have hE_F : ∀ t ≤ T, MeasurableSet[ℱ t] (E t) := fun t ht =>
    (measurableSet_le measurable_const (hS_smeas t ht).measurable).inter
      (measurableSet_le (hV_smeas t ht).measurable measurable_const)
  let G : ℕ → Set Ω := fun k => (⋃ j ∈ Finset.Icc 1 k, E j)ᶜ
  let F : ℕ → Set Ω := fun k => E k ∩ G (k - 1)
  have hG_F : ∀ k ≤ T, MeasurableSet[ℱ k] (G k) := fun k hk => by
    refine MeasurableSet.compl (Finset.measurableSet_biUnion (Finset.Icc 1 k) fun j hj => ?_)
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    exact ℱ.mono hj_le _ (hE_F j (hj_le.trans hk))
  have hF_F : ∀ k ≤ T, MeasurableSet[ℱ k] (F k) := fun k hk =>
    (hE_F k hk).inter (ℱ.mono (Nat.sub_le k 1) _ (hG_F (k - 1) ((Nat.sub_le k 1).trans hk)))
  have hG0 : G 0 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro ω
    simp only [G, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_Icc, not_exists]
    rintro j ⟨hj, hj0⟩
    omega
  have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, S, V]
  have hville : ∀ k ≤ T,
      (∑ t ∈ Finset.Icc 1 k, ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ) +
        ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ ≤ 1 := by
    intro k hk
    induction k with
    | zero => simp [hG0, hM0, Measure.restrict_univ]
    | succ k ih =>
      have hkT : k ≤ T := Nat.le_of_succ_le hk
      have ihk := ih hkT
      have hG_split : G k = F (k + 1) ∪ G (k + 1) := by
        ext ω
        simp only [F, G, Nat.add_sub_cancel, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_iUnion, exists_prop, not_exists, not_and]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [hIcc, Finset.mem_insert]
        by_cases h1 : ∀ j ∈ Finset.Icc 1 k, ω ∉ E j
        · by_cases h2 : ω ∈ E (k + 1)
          · constructor
            · intro _; left; exact ⟨h2, h1⟩
            · intro _; exact h1
          · constructor
            · intro _; right; rintro j (rfl | hj); exact h2; exact h1 j hj
            · intro _; exact h1
        · constructor
          · intro h; exact absurd h1 (not_not.mpr h)
          · rintro (⟨_, h⟩ | h)
            · exact h
            · intro j hj; exact h j (Or.inr hj)
      have hdisj : Disjoint (F (k + 1)) (G (k + 1)) := by
        rw [Set.disjoint_left]
        intro ω hFω hGω
        apply hGω
        refine Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hFω.1⟩⟩
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      have hG_mΩ : MeasurableSet (G (k + 1)) := ℱ.le (k + 1) _ (hG_F (k + 1) hk)
      have hsplit_int : ∫⁻ ω in G k, ENNReal.ofReal (M (k + 1) ω) ∂μ =
          ∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
            ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ := by
        rw [hG_split, lintegral_union hG_mΩ hdisj]
      have hstep_G := hstep_lint k hk (G k) (hG_F k hkT)
      rw [hIcc, Finset.sum_insert hnot]
      calc ∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
            ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ +
            ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ
          = (∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
              ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ) +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ := by ring
        _ = ∫⁻ ω in G k, ENNReal.ofReal (M (k + 1) ω) ∂μ +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ := by rw [← hsplit_int]
        _ ≤ ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ :=
              add_le_add hstep_G le_rfl
        _ = ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ +
              ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ := add_comm _ _
        _ ≤ 1 := ihk
  have hvilleT := le_trans le_self_add (hville T le_rfl)
  let Cval : ℝ := Real.exp (2 * b ^ 2 / c ^ 2)
  have hCval_pos : 0 < Cval := Real.exp_pos _
  have hF_lower : ∀ t ∈ Finset.Icc 1 T,
      ENNReal.ofReal Cval * μ (F t) ≤ ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ := fun t ht => by
    have hlow : ∀ ω ∈ F t, ENNReal.ofReal Cval ≤ ENNReal.ofReal (M t ω) := fun ω hω => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hb_le : b ≤ S t ω := hω.1.1
      have hV_le : V t ω ≤ c ^ 2 := hω.1.2
      have h1 : 2 * b ^ 2 / c ^ 2 ≤ lam * S t ω - (lam ^ 2 / 8) * V t ω := by
        have hlamS : lam * b ≤ lam * S t ω := mul_le_mul_of_nonneg_left hb_le hlam.le
        have hlamV : (lam ^ 2 / 8) * V t ω ≤ (lam ^ 2 / 8) * c ^ 2 :=
          mul_le_mul_of_nonneg_left hV_le (by positivity)
        have hid : lam * b - (lam ^ 2 / 8) * c ^ 2 = 2 * b ^ 2 / c ^ 2 := by
          dsimp [lam]; field_simp [hc.ne']; ring
        linarith
      exact Real.exp_le_exp.mpr h1
    calc ENNReal.ofReal Cval * μ (F t)
        = ∫⁻ _ in F t, ENNReal.ofReal Cval ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ :=
          setLIntegral_mono' (ℱ.le t _ (hF_F t (Finset.mem_Icc.mp ht).2)) hlow
  have hsum_F : ENNReal.ofReal Cval * ∑ t ∈ Finset.Icc 1 T, μ (F t) ≤ 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hF_lower).trans hvilleT
  have hUnion_eq : {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2} = ⋃ t ∈ Finset.Icc 1 T, F t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hSt, hVt⟩
      have hne : ((Finset.Icc 1 T).filter (fun s => ω ∈ E s)).Nonempty :=
        ⟨t, Finset.mem_filter.mpr ⟨ht, hSt, hVt⟩⟩
      let t₀ := ((Finset.Icc 1 T).filter (fun s => ω ∈ E s)).min' hne
      have ht₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      refine ⟨t₀, ht₀_mem.1, ht₀_mem.2, ?_⟩
      simp only [G, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro j hj hEj
      have ht₀1 : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀_mem.1).1
      have ht₀T : t₀ ≤ T := (Finset.mem_Icc.mp ht₀_mem.1).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjt₀ : j ≤ t₀ - 1 := (Finset.mem_Icc.mp hj).2
      have hj_lt : j < t₀ := by omega
      have hj_mem : j ∈ (Finset.Icc 1 T).filter (fun s => ω ∈ E s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_lt.le.trans ht₀T⟩, hEj⟩
      have hle := Finset.min'_le _ j hj_mem
      omega
    · rintro ⟨t, ht, hFt⟩
      exact ⟨t, ht, hFt.1.1, hFt.1.2⟩
  have hmeas_le : μ {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2} ≤
      ∑ t ∈ Finset.Icc 1 T, μ (F t) := by
    rw [hUnion_eq]
    exact measure_biUnion_finset_le (Finset.Icc 1 T) F
  have hprod_le : ENNReal.ofReal Cval * μ {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2} ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans hsum_F
  have h_enn : μ {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(2 * b ^ 2 / c ^ 2))) := by
    have hinv : Real.exp (-(2 * b ^ 2 / c ^ 2)) = Cval⁻¹ := by
      dsimp [Cval]; rw [Real.exp_neg]
    rw [hinv, ENNReal.ofReal_inv_of_pos hCval_pos]
    calc μ {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2}
        = (ENNReal.ofReal Cval)⁻¹ *
            (ENNReal.ofReal Cval * μ {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ S t ω ∧ V t ω ≤ c ^ 2}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCval_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal Cval)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod_le zero_le
      _ = (ENNReal.ofReal Cval)⁻¹ := mul_one _
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (hℱ0 : ℱ 0 = ⊥) (X Lo Up : ℕ → Ω → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hadapt : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (hint : ∀ t ∈ Finset.Icc 1 T, Integrable (X t) μ)
    (hmart : ∀ t ∈ Finset.Icc 1 T, μ[X t | ℱ (t - 1)] =ᵐ[μ] 0)
    (hLo : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (Lo t))
    (hUp : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (Up t))
    (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, Lo t ω ≤ X t ω ∧ X t ω ≤ Up t ω)
    (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    μ.real {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ |∑ s ∈ Finset.Icc 1 t, X s ω| ∧
        ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} ≤
      2 * Real.exp (-(2 * b ^ 2 / c ^ 2)) := by
  have _ := hℱ0
  have _ := hT
  have h1 := one_sided_bound ℱ X Lo Up T hadapt hint hmart hLo hUp hbdd b c hb hc
  have h2 := one_sided_bound ℱ (fun t ω => -X t ω) (fun t ω => -Up t ω) (fun t ω => -Lo t ω) T
    (fun t ht => (hadapt t ht).neg)
    (fun t ht => (hint t ht).neg)
    (fun t ht => by
      have hce : μ[fun ω => -X t ω | ℱ (t - 1)] = μ[-X t | ℱ (t - 1)] := rfl
      filter_upwards [condExp_neg (X t) (ℱ (t - 1)), hmart t ht] with ω h1 h2
      rw [hce, h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero])
    (fun t ht => (hUp t ht).neg)
    (fun t ht => (hLo t ht).neg)
    (fun t ht => (hbdd t ht).mono fun _ h => ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
    b c hb hc
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ |∑ s ∈ Finset.Icc 1 t, X s ω| ∧
        ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} ⊆
      {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, X s ω ∧
        ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} ∪
      {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, (-X s ω) ∧
        ∑ s ∈ Finset.Icc 1 t, ((-Lo s ω) - (-Up s ω)) ^ 2 ≤ c ^ 2} := by
    rintro ω ⟨t, ht, hbt, hVt⟩
    rcases le_or_gt 0 (∑ s ∈ Finset.Icc 1 t, X s ω) with hs | hs
    · left; refine ⟨t, ht, ?_, hVt⟩; rwa [abs_of_nonneg hs] at hbt
    · right; refine ⟨t, ht, ?_, ?_⟩
      · rw [Finset.sum_neg_distrib]; rwa [abs_of_neg hs] at hbt
      · have hV_eq : ∑ s ∈ Finset.Icc 1 t, ((-Lo s ω) - (-Up s ω)) ^ 2 =
            ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 :=
          Finset.sum_congr rfl fun s _ => by ring
        rwa [hV_eq]
  calc μ.real {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ |∑ s ∈ Finset.Icc 1 t, X s ω| ∧
          ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2}
      ≤ μ.real ({ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, X s ω ∧
            ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} ∪
          {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, (-X s ω) ∧
            ∑ s ∈ Finset.Icc 1 t, ((-Lo s ω) - (-Up s ω)) ^ 2 ≤ c ^ 2}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, X s ω ∧
            ∑ s ∈ Finset.Icc 1 t, (Up s ω - Lo s ω) ^ 2 ≤ c ^ 2} +
          μ.real {ω | ∃ t ∈ Finset.Icc 1 T, b ≤ ∑ s ∈ Finset.Icc 1 t, (-X s ω) ∧
            ∑ s ∈ Finset.Icc 1 t, ((-Lo s ω) - (-Up s ω)) ^ 2 ≤ c ^ 2} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(2 * b ^ 2 / c ^ 2)) + Real.exp (-(2 * b ^ 2 / c ^ 2)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(2 * b ^ 2 / c ^ 2)) := (two_mul _).symm
