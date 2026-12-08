-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_2_ii_step1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:19:10.963135+00:00
-- url     : https://prove2.me/submissions/64cc975a-983b-40dc-bd38-90592b99165e

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_24.hex_1b.Thm_DynPrincipalAgent_HJB_ito_indicator_pullout
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42f

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Concatenated contracts, forward utility** (proof of Proposition 4.2 (ii), Step 1, p. 23). Put
`(η^δ, Z^δ) = (η⁰, 0)` on `[t, t₁)` and `(η, Z)` on `[t₁, T]`. If the stochastic integral does not move
on `[t, t₁]` (`J_{t₁} = J_t`, as `Z^δ = 0` there), then for `s ∈ [t₁, T]`
`𝒳^{θ;t,x,η^δ,Z^δ}_s = 𝒳^{θ;t₁,x₁,η,Z}_s` with `x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr`. -/
theorem concat_fwd (hM : M.A22) {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (x : ℝ)
    (η₀ : ℝ≥0 → ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hJ : J t₁ ω = J t ω) (s : ℝ≥0) (hs : t₁ ≤ s) (hsT : s ≤ M.T)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t₁ : ℝ) s)) :
    M.fwd θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
        (fun r ω => if r < t₁ then 0 else Z r ω) J s ω =
      M.fwd θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J s ω := by
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have hs' : (t₁ : ℝ) ≤ s := by exact_mod_cast hs
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  set dc := M.drift θ (fun r ω => if r < t₁ then η₀ r else η r ω)
    (fun r ω => if r < t₁ then 0 else Z r ω) ω with hdc
  -- on `[t, t₁)` the drift is `f(θ; r, η⁰_r)`
  have h1 : ∀ r ∈ Ico (t : ℝ) t₁, dc r = M.f θ r (η₀ r.toNNReal) := by
    intro r hr
    have hr0 : 0 ≤ r := ht0.trans hr.1
    have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
    simp only [hdc, Model.drift, if_pos hlt]
    rw [L34.H_zero M hM θ ⟨hr0, by linarith [hr.2]⟩, add_zero]
  -- on `[t₁, s]` it is the drift of `(η, Z)`
  have h2 : ∀ r ∈ Icc (t₁ : ℝ) s, dc r = M.drift θ η Z ω r := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
    have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
    simp only [hdc, Model.drift, if_neg hge]
  have hi1 : IntegrableOn dc (Ico (t : ℝ) t₁) :=
    (h₀.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ico
  have hi2 : IntegrableOn dc (Icc (t₁ : ℝ) s) :=
    hint.congr_fun (fun r hr => (h2 r hr).symm) measurableSet_Icc
  have hsplit : ∫ r in Icc (t : ℝ) s, dc r =
      (∫ r in Ico (t : ℝ) t₁, dc r) + ∫ r in Icc (t₁ : ℝ) s, dc r := by
    rw [← Ico_union_Icc_eq_Icc htt₁' hs']
    exact setIntegral_union (Set.disjoint_left.2 fun a ha hb => absurd hb.1 (not_le.2 ha.2))
      measurableSet_Icc hi1 hi2
  have he1 : ∫ r in Ico (t : ℝ) t₁, dc r = ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal) := by
    rw [setIntegral_congr_fun measurableSet_Ico h1, integral_Icc_eq_integral_Ico]
  have he2 : ∫ r in Icc (t₁ : ℝ) s, dc r = ∫ r in Icc (t₁ : ℝ) s, M.drift θ η Z ω r :=
    setIntegral_congr_fun measurableSet_Icc h2
  simp only [Model.fwd]
  rw [← hdc, hsplit, he1, he2, hJ]
  ring

/-- **Concatenated contracts, quitting time.** If two utility processes agree on `[t₁, T]` and the
first stays strictly above the lower barrier on `[t, t₁)`, their quitting times (first hitting of
`L̲^θ` in `[t, T]`, resp. `[t₁, T]`) agree. -/
theorem concat_hit {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (u v : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpre : ∀ s, t ≤ s → s < t₁ → 0 < u s ω)
    (huv : ∀ s, t₁ ≤ s → s ≤ M.T → u s ω = v s ω) :
    hittingBtwn u (Iic 0) t M.T ω = hittingBtwn v (Iic 0) t₁ M.T ω := by
  have hset : Icc t M.T ∩ {i | u i ω ∈ Iic (0 : ℝ)} = Icc t₁ M.T ∩ {i | v i ω ∈ Iic (0 : ℝ)} := by
    ext i
    simp only [mem_inter_iff, mem_Icc, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨⟨hti, hiT⟩, hu⟩
      have ht1i : t₁ ≤ i := by
        by_contra h
        exact absurd hu (not_le.2 (hpre i hti (not_le.1 h)))
      exact ⟨⟨ht1i, hiT⟩, by rw [← huv i ht1i hiT]; exact hu⟩
    · rintro ⟨⟨ht1i, hiT⟩, hv⟩
      exact ⟨⟨htt₁.trans ht1i, hiT⟩, by rw [huv i ht1i hiT]; exact hv⟩
  have hex : (∃ j ∈ Icc t M.T, u j ω ∈ Iic (0 : ℝ)) ↔ (∃ j ∈ Icc t₁ M.T, v j ω ∈ Iic (0 : ℝ)) := by
    constructor
    · rintro ⟨j, hj, hju⟩
      have : j ∈ Icc t M.T ∩ {i | u i ω ∈ Iic (0 : ℝ)} := ⟨hj, hju⟩
      rw [hset] at this
      exact ⟨j, this.1, this.2⟩
    · rintro ⟨j, hj, hjv⟩
      have : j ∈ Icc t₁ M.T ∩ {i | v i ω ∈ Iic (0 : ℝ)} := ⟨hj, hjv⟩
      rw [← hset] at this
      exact ⟨j, this.1, this.2⟩
  simp only [hittingBtwn]
  by_cases h : ∃ j ∈ Icc t M.T, u j ω ∈ Iic (0 : ℝ)
  · rw [if_pos h, if_pos (hex.1 h), hset]
  · rw [if_neg h, if_neg (fun h' => h (hex.2 h'))]

end Q42f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace ZeroJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The one-dimensional Brownian motion of a setting, as a `Fin 1`-dimensional standard one. -/
lemma stdBrownian (S : Setting Ω) :
    IsStdBrownian S.P (fun s ω (_ : Fin 1) => S.B s ω) := by
  have := S.isProb
  refine ⟨fun s => measurable_pi_lambda _ fun _ => S.meas s, fun _ => S.brownian, ?_⟩
  exact iIndepFun.of_subsingleton

lemma filt_le (S : Setting Ω) (t : ℝ≥0) (s : ℝ≥0) :
    S.filt t s ≤ brownianFiltration (stdBrownian S) s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) inferInstance) ≤
    (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance)
  have hB : ∀ k ≤ s, Measurable[⨆ j ≤ s, MeasurableSpace.comap
      (fun ω (_ : Fin 1) => S.B j ω) inferInstance] (S.B k) := by
    intro k hk
    have h1 : Measurable[MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B k ω) inferInstance]
        (fun ω (_ : Fin 1) => S.B k ω) := comap_measurable _
    have h2 := (measurable_pi_apply (0 : Fin 1)).comp h1
    exact h2.mono (le_iSup₂_of_le k hk le_rfl) le_rfl
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t ≤ s
  · have : S.shiftB t j = fun ω => S.B (max j t) ω - S.B t ω := rfl
    rw [this]
    exact (hB _ (max_le hj hts)).sub (hB _ hts)
  · have hjt : max j t = t := max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))
    have : S.shiftB t j = fun _ => 0 := by
      funext ω; simp [Setting.shiftB, hjt]
    rw [this]; exact measurable_const

lemma isStronglyProgressive_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := by
  intro i
  refine (hu i).mono ?_
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h i))

/-- Transfer a simple integrand to a larger filtration. -/
def liftSI {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : SimpleIntegrand 𝓖 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := H.ξ
  meas := fun i => (H.meas i).mono (h _)
  sq := H.sq

lemma isItoIntegral_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) : IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hp, hl⟩, ha, Hs, h1, h2⟩ := hJ
  exact ⟨⟨isStronglyProgressive_mono h hp, hl⟩, fun i => (ha i).mono (h i),
    fun m => liftSI h (Hs m), h1, h2⟩

theorem itoIntegral_zero_ae (S : Setting Ω) (t T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Set.Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = 0 := by
  have := S.isProb
  have hB := stdBrownian S
  have hJ' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (fun _ _ => 0) J :=
    isItoIntegral_mono (fun s => filt_le S t s) hJ
  have hpt : ∀ u ≤ T, J u =ᵐ[S.P] fun _ => 0 :=
    ito_unique_ae (j := 0) hB hJ' ito_zero (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂S.P, ∀ d ∈ D ∩ Set.Iic T, J d ω = 0 := by
    rw [ae_ball_iff (hDc.mono inter_subset_left)]
    intro d hd
    exact hpt d hd.2
  by_cases htT : t ≤ T
  swap
  · exact Filter.Eventually.of_forall fun ω s hts hsT => absurd (le_trans hts hsT) htT
  filter_upwards [hD, hc, hpt t htT] with ω hω hcω htω
  intro s hts hsT
  rcases eq_or_lt_of_le htT with hEq | hlt
  · have : s = t := le_antisymm (hEq ▸ hsT) hts
    rw [this]; exact htω
  · have hEqOn : EqOn (fun s => J s ω) (fun _ => (0:ℝ)) (Icc t T) := by
      refine Set.EqOn.of_subset_closure (s := Ioo t T ∩ D) ?_ hcω continuousOn_const
        (fun d hd => Ioo_subset_Icc_self hd.1) ?_
      · intro d hd
        exact hω d ⟨hd.2, le_of_lt hd.1.2⟩
      · rw [← closure_Ioo (ne_of_lt hlt)]
        calc closure (Ioo t T) ⊆ closure (closure (Ioo t T ∩ D)) :=
              closure_mono (hDd.open_subset_closure_inter isOpen_Ioo)
          _ = closure (Ioo t T ∩ D) := closure_closure
    exact hEqOn ⟨hts, hsT⟩

end ZeroJ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Cumulative energy `q(s) = ∫₀ˢ |G|²`. -/
noncomputable def qq (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) s, ‖G x.toNNReal ω‖ₑ ^ 2

lemma qq_mono (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone (fun s => qq G s ω) := fun _ _ h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The cumulative energy of a progressive process is progressive. -/
lemma qq_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (i : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Iic i × Ω => qq G p.1 p.2) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  have he : Measurable (fun q : (Iic i × Ω) × ℝ =>
      ((⟨min q.2.toNNReal i, mem_Iic.2 (min_le_right _ _)⟩ : Iic i), q.1.2)) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun q : (Iic i × Ω) × ℝ => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) :=
    (((hG i).comp_measurable he).measurable.enorm).pow_const 2
  set S : Set ((Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real))
  have hf := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : Iic i × Ω => qq G p.1 p.2) = fun p => ∫⁻ y : ℝ,
      S.indicator (fun q => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) (p, y) := by
    funext p
    rw [qq, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0:ℝ) ((p.1 : ℝ≥0) : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ S from hx)]
      have : x.toNNReal ≤ i :=
        Real.toNNReal_le_iff_le_coe.2 (le_trans hx.2 (by exact_mod_cast p.1.2))
      simp only [min_eq_left this]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ S from hx)]
  rw [heq]; exact hf

/-- The quadratic-variation cut `G · 1{q ≤ n}`. -/
noncomputable def cutQ (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if qq G s ω ≤ n then G s ω else 0

lemma cutQ_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (n : ℝ≥0∞) : IsStronglyProgressive 𝓕 (cutQ n G) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Iic i × Ω | qq G p.1 p.2 ≤ n} := measurableSet_le (qq_prog hG i) measurable_const
  exact StronglyMeasurable.ite hs (hG i) stronglyMeasurable_const

lemma cutQ_abs (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : |cutQ n G s ω| ≤ |G s ω| := by
  simp only [cutQ]; split_ifs <;> simp

lemma cutQ_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (n : ℝ≥0∞) : L2F 𝓕 P T (cutQ n G) := by
  refine ⟨cutQ_prog hG.1 n, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cutQ_abs n G _ ω)) 2

/-- The quadratic variation of the cut process is at most `n`. -/
lemma cutQ_qv (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 ≤ n := by
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set D : Set ℝ := {x | qq G x.toNNReal ω ≤ n} with hD
  have hDm : MeasurableSet D :=
    measurableSet_le (show Monotone (fun x : ℝ => qq G x.toNNReal ω) from
      fun _ _ h => qq_mono G ω (Real.toNNReal_le_toNNReal h)).measurable measurable_const
  have h1 : ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 = ∫⁻ x in Icc (0:ℝ) T ∩ D, f x := by
    rw [inter_comm, ← setLIntegral_indicator hDm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]; simp only [cutQ, show qq G x.toNNReal ω ≤ n from hx, if_true, hf]
    · rw [indicator_of_notMem hx]
      simp only [cutQ, show ¬ qq G x.toNNReal ω ≤ n from hx, if_false]; simp
  rw [h1]
  set S := Icc (0:ℝ) T ∩ D with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  obtain ⟨u, hu, hut, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  set d := sSup S
  have hsub : S ⊆ (⋃ k, Icc (0:ℝ) (u k)) ∪ {d} := by
    intro x hx
    rcases eq_or_lt_of_le (le_csSup hbdd hx) with h | h
    · exact Or.inr h
    · obtain ⟨k, hk⟩ := (hut.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨k, hx.1.1, le_of_lt hk⟩)
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in (⋃ k, Icc (0:ℝ) (u k)) ∪ {d}, f x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x) + ∫⁻ x in ({d} : Set ℝ), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := by
        rw [setLIntegral_measure_zero ({d} : Set ℝ) f (by simp), add_zero]
    _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
        rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
          Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl (hu h))]
        exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
    _ ≤ n := by
        refine iSup_le fun k => ?_
        have hk := (huS k).2
        have h0 : 0 ≤ u k := (huS k).1.1
        simp only [hD, mem_setOf_eq, qq, Real.coe_toNNReal _ h0] at hk
        exact hk

end Cut
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Conv

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

/-- The path `r ↦ G_r(ω)²` is integrable on `[a, T]` when the energy on `[0, T]` is finite. -/
lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ω : Ω)
    (hfin : ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [min_toNNReal hr.2]
  · have h1 : ∫⁻ r in Icc a T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc ha le_rfl)) hfin
    simpa [HasFiniteIntegral, enorm_pow] using h1

lemma energy_ae_fin {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) : ∀ᵐ ω ∂P, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ := by
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  exact ae_lt_top' hGm.aemeasurable hG.2.ne

/-- Itô isometry for the difference of two Itô integrals, bounded on `[0, u]`. -/
lemma ito_iso_diff_u (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have h₁' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₁ J₁ := ZeroJ.isItoIntegral_mono hle h₁
  have h₂' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₂ J₂ := ZeroJ.isItoIntegral_mono hle h₂
  have hd := Peng1990.SMP.ito_add (fun s => S.meas s) h₁' (Peng1990.SMP.ito_smul h₂' (-1))
  have iso := Peng1990.SMP.ito_isometry (j := 0) (j' := 0) hB hd hd hu
  have hm := Peng1990.SMP.ito_memLp (j := 0) hB hd hu
  simp only [if_true] at iso
  have hL : ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, (J₁ u ω + -1 * J₂ u ω) * (J₁ u ω + -1 * J₂ u ω) ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
    ring_nf
  rw [hL, iso]
  refine (ofReal_int_le (Filter.Eventually.of_forall fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)).trans
    (lintegral_mono fun ω => ?_)
  refine (ofReal_int_le (Filter.Eventually.of_forall fun r => mul_self_nonneg _)).trans ?_
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

/-- An Itô integral whose integrand vanishes before `t` vanishes at time `t`. -/
lemma ito_eq_zero_at (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    J t =ᵐ[S.P] fun _ => 0 := by
  have hle := ito_iso_diff_u S hJ (ito_zero (W := S.B)) htT
  have hz : ∀ ω, ∫⁻ r in Icc (0:ℝ) t, ‖H r.toNNReal ω - (fun _ _ => (0:ℝ)) r.toNNReal ω‖ₑ ^ 2
      = 0 := by
    intro ω
    rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := (0:ℝ)) (b := (t:ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ≥0∞)) fun r hr => ?_]
    · simp
    have : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
    simp [h0 _ this ω]
  simp only [hz, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hJm : Measurable (J t) := ((hJ.2.1 t).mono ((S.filt t).le t)).measurable
  have := (lintegral_eq_zero_iff ((hJm.sub measurable_const).enorm.pow_const 2)).1 hle
  filter_upwards [this] with ω hω
  simpa using hω

/-- `L²` convergence of Itô integrals from dominated almost-everywhere convergence of the
integrands (dominated convergence + Itô isometry). -/
lemma ito_L2_conv (S : Setting Ω) {t T : ℝ≥0} {H : ℕ → ℝ≥0 → Ω → ℝ} {H₀ G : ℝ≥0 → Ω → ℝ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    (hJ : ∀ N, IsItoIntegral (S.filt t) S.P T S.B (H N) (J N))
    (hJ₀ : IsItoIntegral (S.filt t) S.P T S.B H₀ J₀)
    (hG : L2F (S.filt t) S.P T G)
    (hbd : ∀ N s ω, |H N s ω - H₀ s ω| ≤ |G s ω|)
    (hconv : ∀ ω, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)),
        Tendsto (fun N => H N r.toNNReal ω) atTop (𝓝 (H₀ r.toNNReal ω))) :
    Tendsto (fun N => ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hle : ∀ N, ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂P ≤ e N := fun N =>
    ito_iso_diff_u S (hJ N) hJ₀ le_rfl
  have hpt : ∀ N ω r, ‖H N r ω - H₀ r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
    intro N ω r
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hbd N r ω)) 2
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have hjN : ∀ N, Measurable (fun p : ℝ × Ω =>
      ‖H N (min p.1.toNNReal T) p.2 - H₀ (min p.1.toNNReal T) p.2‖ₑ ^ 2) := fun N =>
    ((prog_joint (hJ N).1.1 T).measurable.sub
      (prog_joint hJ₀.1.1 T).measurable).enorm.pow_const 2
  have hmeasN : ∀ N, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
      ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2) := by
    intro N
    have := (hjN N).lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hG.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hG.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne ?_
    · intro N
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖H N (min r.toNNReal T) w - H₀ (min r.toNNReal T) w‖ₑ ^ 2) (hjN N) (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · filter_upwards [hconv ω hω] with r hr
      have h1 : Tendsto (fun N => H N r.toNNReal ω - H₀ r.toNNReal ω) atTop (𝓝 0) := by
        simpa using hr.sub_const (H₀ r.toNNReal ω)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto _ |>.comp h1)
      simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le) hle

/-- `L²` convergence gives almost-everywhere convergence along a subsequence. -/
lemma subseq_of_L2 {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, AEMeasurable (f N) P) (hg : AEMeasurable g P)
    (h : Tendsto (fun N => ∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hb : ∀ N, P {ω | ε ≤ edist (f N ω) (g ω)} ≤ (∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) / ε ^ 2 := by
    intro N
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf N).sub hg).enorm.pow_const 2) hε2 (ENNReal.pow_ne_top hεt))
    simp only [mem_setOf_eq, edist_eq_enorm_sub] at hω ⊢
    exact pow_le_pow_left₀ bot_le hω 2
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le) hb

/-- The cumulative energy is left-continuous: if it exceeds `n` at `r > 0`, it already exceeds
`n` strictly before `r`. -/
lemma qq_left (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {n : ℝ≥0∞}
    (h : n < Cut.qq G r ω) : ∃ s < r, n < Cut.qq G s ω := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' hr
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  have hsub : Ico (0:ℝ) r ⊆ ⋃ k, Icc (0:ℝ) (u k) := by
    intro x hx
    have hx' : x.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
    obtain ⟨k, hk⟩ := (hu2.eventually (lt_mem_nhds hx')).exists
    refine mem_iUnion.2 ⟨k, hx.1, ?_⟩
    have := (Real.toNNReal_lt_iff_lt_coe hx.1).1 hk
    exact this.le
  have hq : Cut.qq G r ω ≤ ⨆ k, Cut.qq G (u k) ω := by
    calc Cut.qq G r ω = ∫⁻ x in Ico (0:ℝ) r, f x := by
          rw [Cut.qq]; exact (setLIntegral_congr Ico_ae_eq_Icc).symm
      _ ≤ ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := lintegral_mono_set hsub
      _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
          rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
            Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl
              (by exact_mod_cast hu.monotone h))]
          exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
      _ = ⨆ k, Cut.qq G (u k) ω := rfl
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (lt_of_lt_of_le h hq)
  exact ⟨u k, (hu1 k).2, hk⟩

end Conv
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The cut `1_A 1_{(a,b]} G`. -/
lemma cut_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    IsStronglyProgressive 𝓕 (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  classical
  intro i
  let _ : MeasurableSpace Ω := 𝓕 i
  by_cases hai : a ≤ i
  · have hS : MeasurableSet {q : Iic i × Ω | (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A} :=
      (((measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)).preimage measurable_fst).inter
        (measurable_snd ((𝓕.mono hai) _ hA))
    have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun q =>
        if (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A then G q.1 q.2 else 0 := by
      funext q
      by_cases h1 : a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b
      · by_cases h2 : q.2 ∈ A
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [heq]
    exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const
  · have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun _ => 0 := by
      funext q
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hai (le_of_lt (lt_of_lt_of_le h1 q.1.2))
    rw [heq]; exact stronglyMeasurable_const

lemma cut_abs (G : ℝ≥0 → Ω → ℝ) (A : Set Ω) (a b s : ℝ≥0) (ω : Ω) :
    |(if a < s ∧ s ≤ b then A.indicator (G s) ω else 0)| ≤ |G s ω| := by
  split_ifs
  · by_cases h : ω ∈ A
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · simp

lemma cut_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    L2F 𝓕 P T (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  refine ⟨cut_prog hG.1 hA, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cut_abs G A a b _ ω)) 2

/-- Conditional unit mean of a BMO stochastic exponential: for `A ∈ 𝓕ᵗₛ`,
`E[1_A exp(∫ₛᵀ β dB - ½ ∫ₛᵀ β²)] = P(A)`. -/
theorem cond_unit_mean (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = S.P A := by
  have := S.isProb
  set P := S.P with hPdef
  set G := startAt t β with hGdef
  have hG : L2F (S.filt t) P T G := hI.1
  set G' : ℝ≥0 → Ω → ℝ := fun r ω => if s < r ∧ r ≤ T then A.indicator (G r) ω else 0
    with hG'def
  have hG'L : L2F (S.filt t) P T G' := cut_L2F hG hA
  have h0' : ∀ r : ℝ≥0, r < t → ∀ ω, G' r ω = 0 := by
    intro r hr ω
    simp only [hG'def]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact absurd (lt_of_lt_of_le h1 (le_of_lt (lt_of_lt_of_le hr hts))) (lt_irrefl _)
  obtain ⟨J', hJ'⟩ := DynPrincipalAgent.HJB.ito_exists_filt S t T G' hG'L h0'
  have hstart : startAt t G' = G' := by
    funext r ω; simp only [startAt]; split_ifs with h
    · rfl
    · exact (h0' r (not_le.1 h) ω).symm
  have hpull := DynPrincipalAgent.HJB.ito_indicator_pullout S hsT le_rfl hA hI hJ'
  have hJ't := Conv.ito_eq_zero_at S ht hJ' h0'
  have hbmo' : ∀ u : ℝ≥0, t ≤ u → u ≤ T → ∀ A' : Set Ω, MeasurableSet[S.filt t u] A' →
      ∫⁻ ω in A', ∫⁻ r in Icc (u : ℝ) T, ‖G' r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A' := by
    intro u h1 h2 A' hA'
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hβ u h1 h2 A' hA')
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) 2
    refine (cut_abs G A s T _ ω).trans ?_
    simp only [hGdef, startAt]; split_ifs <;> simp
  have hK1 := DynPrincipalAgent.HJB.exp_bmo_unit_mean S t T ht G' J' K hbmo'
    (by rw [hstart]; exact hJ')
  -- the energy of the cut
  have hE : ∀ ω, ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
      A.indicator (fun ω => ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 : ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
          ∫ r in Icc (t : ℝ) T, (Ioc (s : ℝ) T).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans t.2 hr.1
        have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1
        have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
        simp only [hG'def, hGdef, startAt, htr, if_true, indicator_of_mem hω]
        by_cases hsr : (s : ℝ) < r
        · have hsr' : s < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hsr
          rw [if_pos ⟨hsr', hrT⟩, indicator_of_mem (show r ∈ Ioc (s : ℝ) T from ⟨hsr, hr.2⟩)]
        · have hsr' : ¬ s < r.toNNReal := fun h => hsr (Real.lt_toNNReal_iff_coe_lt.1 h)
          rw [if_neg (fun h => hsr' h.1), indicator_of_notMem (fun h => hsr h.1)]
          simp
      rw [h1, setIntegral_indicator measurableSet_Ioc,
        show Icc (t : ℝ) T ∩ Ioc (s : ℝ) T = Ioc (s : ℝ) T from
          inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by exact_mod_cast hts) le_rfl)),
        integral_Icc_eq_integral_Ioc]
    · rw [indicator_of_notMem hω]
      have : ∀ r : ℝ, (G' r.toNNReal ω) ^ 2 = 0 := fun r => by
        simp only [hG'def, indicator_of_notMem hω]; split_ifs <;> simp
      simp [this]
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp
      (J' T ω - J' t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2)) =
      A.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2))) ω +
      Aᶜ.indicator (fun _ => 1) ω := by
    filter_upwards [hpull, hJ't] with ω h1 h2
    rw [h1, h2, hE ω]
    by_cases hω : ω ∈ A
    · simp [indicator_of_mem hω, hω]
    · simp [indicator_of_notMem hω, hω]
  have hAm : MeasurableSet A := (S.filt t).le s _ hA
  rw [lintegral_congr_ae hae, lintegral_add_right _ (measurable_const.indicator hAm.compl),
    lintegral_indicator hAm, lintegral_indicator hAm.compl] at hK1
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at hK1
  have hsum : P A + P Aᶜ = 1 := prob_add_prob_compl hAm
  have hne : P Aᶜ ≠ ⊤ := measure_ne_top _ _
  rw [← hsum] at hK1
  exact (ENNReal.add_left_inj hne).1 hK1

end K2a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q42g

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **A stochastic integral does not move where the integrand vanishes.** If `I = ∫ G dB` (for the
filtration `𝔽^t`) and `G_s = 0` for `a < s < b`, then `I_b = I_a` almost surely. -/
theorem ito_flat (S : Setting Ω) {t T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {G I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hG : ∀ s ω, a < s → s < b → G s ω = 0) :
    I b =ᵐ[S.P] I a := by
  have hPprob := S.isProb
  set H' : ℝ≥0 → Ω → ℝ := fun s ω => if a < s ∧ s ≤ b then (univ : Set Ω).indicator (G s) ω else 0
    with hH'
  have hL2 : L2F (S.filt t) S.P T H' := K2a.cut_L2F hI.1 MeasurableSet.univ
  have h0 : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) (fun _ _ => 0) := ito_zero
  have hnull : ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P
      ({(b : ℝ)} ×ˢ (univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod]
    have : (volume.restrict (Icc 0 (T : ℝ))) {(b : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le) bot_le
    rw [this, zero_mul]
  have hae : ∀ᵐ q : ℝ × Ω ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) q.1.toNNReal q.2 = H' q.1.toNNReal q.2 := by
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun q hq => ?_
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true] at hq
    simp only [hH', indicator_univ]
    split_ifs with h
    · rcases h.2.lt_or_eq with hlt | heq
      · exact (hG _ q.2 h.1 hlt).symm
      · exfalso
        have hbpos : (0 : ℝ≥0) < b := lt_of_le_of_lt (zero_le (a := a)) (heq ▸ h.1)
        have hq0 : 0 < q.1 := by
          by_contra hneg
          rw [not_lt] at hneg
          rw [Real.toNNReal_of_nonpos hneg] at heq
          exact (ne_of_gt hbpos) heq.symm
        apply hq
        rw [← heq, Real.coe_toNNReal _ hq0.le]
    · rfl
  have hJ' : IsItoIntegral (S.filt t) S.P T S.B H' (fun _ _ => 0) := ito_congr_integrand h0 hL2 hae
  have hp := ito_indicator_pullout S hab hbT MeasurableSet.univ hI hJ'
  filter_upwards [hp] with ω hω
  simp only [indicator_univ] at hω
  linarith

end Q42g
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q23

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `B^t_k` is `𝓕^t_i`-measurable for `k ≤ i`. -/
lemma shiftB_meas (S : Setting Ω) (t : ℝ≥0) {k i : ℝ≥0} (hki : k ≤ i) :
    Measurable[S.filt t i] (S.shiftB t k) := by
  have h := (Filtration.stronglyAdapted_natural
    (u := S.shiftB t) (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) k)
  exact (h.mono ((S.filt t).mono hki)).measurable

/-- **Nested shifted filtrations.** For `t ≤ t'`, `𝓕^{t'}_s ⊆ 𝓕^t_s` for every `s`. -/
theorem filt_anti (S : Setting Ω) {t t' : ℝ≥0} (htt' : t ≤ t') (s : ℝ≥0) :
    S.filt t' s ≤ S.filt t s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t' j) _) ≤ S.filt t s
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t' ≤ s
  · have heq : S.shiftB t' j = fun ω => S.shiftB t (max j t') ω - S.shiftB t t' ω := by
      funext ω
      simp only [Setting.shiftB, max_eq_left (le_max_of_le_right htt' : t ≤ max j t'),
        max_eq_left htt']
      ring
    rw [heq]
    exact (shiftB_meas S t (max_le hj hts)).sub (shiftB_meas S t hts)
  · have heq : S.shiftB t' j = fun _ => 0 := by
      funext ω
      simp only [Setting.shiftB]
      rw [max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))]
      ring
    rw [heq]; exact measurable_const

/-- **Itô integrals and larger filtrations.** If `J` is the Itô integral of `H` for a filtration `𝓕`,
it is also the Itô integral of `H` for every larger filtration `𝓖 ≥ 𝓕`. -/
theorem ito_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hprog, hsq⟩, hadapt, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨fun i => (hprog i).mono ?_, hsq⟩, fun i => (hadapt i).mono (h𝓕𝓖 i), ?_⟩
  · exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h𝓕𝓖 i))
  · let Gs : ℕ → SimpleIntegrand 𝓖 P T := fun m =>
      { r := (Hs m).r, t := (Hs m).t, mono := (Hs m).mono, start := (Hs m).start,
        finish := (Hs m).finish, ξ := (Hs m).ξ,
        meas := fun i => ((Hs m).meas i).mono (h𝓕𝓖 _), sq := (Hs m).sq }
    exact ⟨Gs, hconv, hconvJ⟩

end Q23
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Itô integrals are determined up to versions.** An adapted version of an Itô integral is again
an Itô integral of the same integrand. -/
theorem ito_version {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hJ' : StronglyAdapted 𝓕 J')
    (hver : ∀ s ≤ T, J' s =ᵐ[P] J s) : IsItoIntegral 𝓕 P T W H J' := by
  obtain ⟨hL2, -, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨hL2, hJ', Hs, hconv, fun s hs => ?_⟩
  refine (hconvJ s hs).congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hver s hs] with ω hω
  rw [hω]

/-- **Concatenated sensitivity, stochastic integral** (proof of Proposition 4.2 (ii), Step 1). Let
`t ≤ t₁ ≤ T` and let `J₁` be a continuous version of `∫ Z dB` on `[t₁, T]` for `𝔽^{t₁}`. The
concatenated sensitivity `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` has the continuous version
`J_s = J₁_{s ∨ t₁} − J₁_{t₁}` of `∫ Z^δ dB` on `[t, T]` for `𝔽^t`. -/
theorem concat_stochInt {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z J₁ : ℝ≥0 → Ω → ℝ} (hJ₁ : M.IsStochInt S t₁ Z J₁) :
    M.IsStochInt S t (fun r ω => if r < t₁ then 0 else Z r ω)
      (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by
  obtain ⟨hI₁, hcont⟩ := hJ₁
  have hst : startAt t (fun r ω => if r < t₁ then 0 else Z r ω) = startAt t₁ Z := by
    funext r ω
    simp only [startAt]
    by_cases h : t₁ ≤ r
    · rw [if_pos (htt₁.trans h), if_neg (not_lt.2 h), if_pos h]
    · rw [if_neg h, if_pos (lt_of_not_ge h)]
      split_ifs <;> rfl
  -- `J₁` does not move on `[0, t₁]`
  have hflat : ∀ s ≤ t₁, J₁ s =ᵐ[S.P] 0 := by
    intro s hs
    have h1 := Q42g.ito_flat S (zero_le (a := s)) (hs.trans ht₁T) hI₁
      (fun r ω _ hr => by
        simp only [startAt]
        rw [if_neg (not_le.2 (lt_of_lt_of_le hr hs))])
    filter_upwards [h1, ito_zero_at_zero hI₁] with ω hω h0
    rw [hω, h0]
  refine ⟨?_, ?_⟩
  · rw [hst]
    refine ito_version (Q23.ito_mono (fun s => Q23.filt_anti S htt₁ s) hI₁) ?_ ?_
    · intro s
      by_cases h : s < t₁
      · have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun _ => (0 : ℝ) := by
          funext ω; rw [max_eq_right h.le, sub_self]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]; exact stronglyMeasurable_const
      · have hle : t₁ ≤ s := not_lt.1 h
        have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun ω => J₁ s ω - J₁ t₁ ω := by
          funext ω; rw [max_eq_left hle]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]
        refine StronglyMeasurable.mono ?_ (Q23.filt_anti S htt₁ s)
        exact (hI₁.2.1 s).sub ((hI₁.2.1 t₁).mono ((S.filt t₁).mono hle))
    · intro s hs
      by_cases h : s < t₁
      · filter_upwards [hflat s h.le] with ω hω
        simp only [max_eq_right h.le, sub_self, hω, Pi.zero_apply]
      · have hle : t₁ ≤ s := not_lt.1 h
        filter_upwards [hflat t₁ le_rfl] with ω hω
        simp only [max_eq_left hle, hω, Pi.zero_apply, sub_zero]
  · filter_upwards [hcont] with ω hω
    have hmap : MapsTo (fun s : ℝ≥0 => max s t₁) (Icc t M.T) (Icc t₁ M.T) :=
      fun s hs => ⟨le_max_right _ _, max_le hs.2 ht₁T⟩
    exact (hω.comp (continuous_id.max continuous_const).continuousOn hmap).sub continuousOn_const

end Q42h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42i

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Conditional bounds survive an independent enlargement.** Let `𝒢` be independent of `ℋ`, let
`ℱ' ≤ ℋ`, and let `Y ≥ 0` be `ℋ`-measurable with `E[Y; A'] ≤ c P(A')` for every `A' ∈ ℱ'`. Then
`E[Y; A] ≤ c P(A)` for every `A ∈ 𝒢 ∨ ℱ'`. -/
theorem indep_bmo {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A := by
  have hF : F' ≤ mΩ := hFH.trans hH
  have hYfin : ∫⁻ ω, Y ω ∂P ≠ ∞ := by
    have := hbmo univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at this
    exact ne_top_of_le_ne_top hc this
  haveI : IsFiniteMeasure (P.withDensity Y) := isFiniteMeasure_withDensity hYfin
  -- the density of `Y P` on `ℱ'`
  set ρ := P.trim hF with hρ
  set ν := (P.withDensity Y).trim hF with hν
  have hνρ : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [hρ, trim_measurableSet_eq hF hs] at hs0
    rw [hν, trim_measurableSet_eq hF hs]
    exact withDensity_absolutelyContinuous P Y hs0
  set Y' := ν.rnDeriv ρ with hY'
  have hY'm : Measurable[F'] Y' := Measure.measurable_rnDeriv ν ρ
  have hY'set : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y' ω ∂P = ∫⁻ ω in A, Y ω ∂P := by
    intro A hA
    rw [← setLIntegral_trim hF hY'm hA, Measure.setLIntegral_rnDeriv hνρ, hν,
      trim_measurableSet_eq hF hA, withDensity_apply _ (hF _ hA)]
  -- `Y' ≤ c` almost surely
  have hY'c : ∀ᵐ ω ∂P, Y' ω ≤ c := by
    have : ∀ᵐ ω ∂ρ, Y' ω ≤ (fun _ => c) ω := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hY'm fun s hs _ => ?_
      rw [setLIntegral_trim hF hY'm hs, hY'set s hs, setLIntegral_const, hρ,
        trim_measurableSet_eq hF hs]
      exact hbmo s hs
    exact ae_of_ae_trim hF this
  -- rectangles `g ∩ a`
  have hrect : ∀ g a, MeasurableSet[G] g → MeasurableSet[F'] a →
      ∫⁻ ω in g ∩ a, Y ω ∂P = ∫⁻ ω in g ∩ a, Y' ω ∂P := by
    intro g a hg ha
    have key : ∀ W : Ω → ℝ≥0∞, Measurable[H] W →
        ∫⁻ ω in g ∩ a, W ω ∂P = P g * ∫⁻ ω in a, W ω ∂P := by
      intro W hW
      rw [← lintegral_indicator ((hG _ hg).inter (hF _ ha)), ← lintegral_indicator (hF _ ha)]
      have : (g ∩ a).indicator W = fun ω => g.indicator (fun _ => (1 : ℝ≥0∞)) ω * a.indicator W ω := by
        funext ω
        by_cases h1 : ω ∈ g <;> by_cases h2 : ω ∈ a <;> simp [h1, h2, indicator]
      have hgm : Measurable[G] (g.indicator (fun _ => (1 : ℝ≥0∞))) :=
        Measurable.indicator measurable_const hg
      have ham : Measurable[H] (a.indicator W) := hW.indicator (hFH _ ha)
      rw [this, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hH hind
        hgm ham, lintegral_indicator_const (hG _ hg), one_mul]
    rw [key Y hY, key Y' (hY'm.mono hFH le_rfl), hY'set a ha]
  -- extension to `𝒢 ∨ ℱ'`
  have hGF : G ⊔ F' ≤ mΩ := sup_le hG hF
  set C : Set (Set Ω) := {s | ∃ g a, MeasurableSet[G] g ∧ MeasurableSet[F'] a ∧ s = g ∩ a} with hC
  have hgen : G ⊔ F' = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le (fun g hg => ?_) (fun a ha => ?_)) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨g, univ, hg, MeasurableSet.univ,
        (inter_univ g).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, a, MeasurableSet.univ, ha,
        (univ_inter a).symm⟩
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨g, a, hg, ha, rfl⟩ := hs
      exact MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
  have hpi : IsPiSystem C := by
    rintro s ⟨g1, a1, hg1, ha1, rfl⟩ t ⟨g2, a2, hg2, ha2, rfl⟩ _
    refine ⟨g1 ∩ g2, a1 ∩ a2, hg1.inter hg2, ha1.inter ha2, ?_⟩
    ext ω; simp only [mem_inter_iff]; tauto
  have hY'fin : ∫⁻ ω, Y' ω ∂P ≠ ∞ := by
    have := hY'set univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this]; exact hYfin
  haveI : IsFiniteMeasure (P.withDensity Y') := isFiniteMeasure_withDensity hY'fin
  have hext : (P.withDensity Y).trim hGF = (P.withDensity Y').trim hGF := by
    refine ext_of_generate_finite C hgen hpi (fun s hs => ?_) ?_
    · obtain ⟨g, a, hg, ha, rfl⟩ := hs
      have hm : MeasurableSet[G ⊔ F'] (g ∩ a) :=
        MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
      rw [trim_measurableSet_eq hGF hm, trim_measurableSet_eq hGF hm,
        withDensity_apply _ (hGF _ hm), withDensity_apply _ (hGF _ hm), hrect g a hg ha]
    · rw [trim_measurableSet_eq hGF MeasurableSet.univ, trim_measurableSet_eq hGF MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        ← inter_univ univ, hrect univ univ MeasurableSet.univ MeasurableSet.univ]
  intro A hA
  have h1 : ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, Y' ω ∂P := by
    rw [← withDensity_apply _ (hGF _ hA), ← withDensity_apply _ (hGF _ hA),
      ← trim_measurableSet_eq hGF hA, ← trim_measurableSet_eq hGF hA, hext]
  rw [h1]
  calc ∫⁻ ω in A, Y' ω ∂P ≤ ∫⁻ _ in A, c ∂P := lintegral_mono_ae (ae_restrict_of_ae hY'c)
    _ = c * P A := setLIntegral_const _ _

end Q42i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42j

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `σ(B_r : r ≤ t₁)`. -/
abbrev pastσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (q : Iic t₁) => S.B q ω) MeasurableSpace.pi

/-- `σ(B_{t₁+u} − B_{t₁} : u ≥ 0)`. -/
abbrev futσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) MeasurableSpace.pi

lemma past_le (S : Setting Ω) (t₁ : ℝ≥0) : pastσ S t₁ ≤ mΩ := by
  have h : Measurable (fun ω (q : Iic t₁) => S.B q ω) := measurable_pi_lambda _ fun q => S.meas q
  exact h.comap_le

lemma fut_le (S : Setting Ω) (t₁ : ℝ≥0) : futσ S t₁ ≤ mΩ :=
  (measurable_pi_lambda _ fun _ => (S.meas _).sub (S.meas _)).comap_le

lemma indep_past_fut (S : Setting Ω) (t₁ : ℝ≥0) : Indep (pastσ S t₁) (futσ S t₁) S.P := by
  have h := S.brownian.toIsPreBrownianReal.indepFun_shift t₁
  rw [IndepFun_iff_Indep] at h
  exact h.symm

lemma B_past (S : Setting Ω) {t₁ r : ℝ≥0} (hr : r ≤ t₁) : Measurable[pastσ S t₁] (S.B r) := by
  have h : Measurable[pastσ S t₁] (fun ω (q : Iic t₁) => S.B q ω) := comap_measurable _
  exact (measurable_pi_apply (⟨r, hr⟩ : Iic t₁)).comp h

lemma shift_fut (S : Setting Ω) (t₁ j : ℝ≥0) : Measurable[futσ S t₁] (S.shiftB t₁ j) := by
  have : S.shiftB t₁ j = (fun f : ℝ≥0 → ℝ => f (max j t₁ - t₁)) ∘
      (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) := by
    funext ω
    simp only [Setting.shiftB, Function.comp_apply, add_tsub_cancel_of_le (le_max_right j t₁)]
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma filt_fut (S : Setting Ω) (t₁ s : ℝ≥0) : S.filt t₁ s ≤ futσ S t₁ := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t₁ j) _) ≤ _
  exact iSup₂_le fun j _ => (shift_fut S t₁ j).comap_le

lemma filt_split (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) {s s' : ℝ≥0} (hss' : s ≤ s') :
    S.filt t s ≤ pastσ S t₁ ⊔ S.filt t₁ s' := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) _) ≤ _
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  by_cases hj1 : j ≤ t₁
  · have : Measurable[pastσ S t₁] (S.shiftB t j) :=
      (B_past S (max_le hj1 htt₁)).sub (B_past S htt₁)
    exact this.mono le_sup_left le_rfl
  · have hj1' : t₁ ≤ j := (not_le.1 hj1).le
    have heq : S.shiftB t j = fun ω => S.shiftB t₁ j ω + (S.B t₁ ω - S.B t ω) := by
      funext ω
      simp only [Setting.shiftB, max_eq_left hj1', max_eq_left (htt₁.trans hj1')]
      ring
    rw [heq]
    exact ((Q23.shiftB_meas S t₁ (hj.trans hss')).mono le_sup_right le_rfl).add
      (((B_past S le_rfl).sub (B_past S htt₁)).mono le_sup_left le_rfl)

lemma lint_meas {α : Type} (m : MeasurableSpace α) {g : ℝ × α → ℝ≥0∞}
    (hg : Measurable[(borel ℝ).prod m] g) (a b : ℝ) :
    Measurable[m] (fun x => ∫⁻ r in Icc a b, g (r, x)) := by
  letI : MeasurableSpace α := m
  have hg' : Measurable g := hg
  have h := (hg'.indicator (measurableSet_Icc.prod MeasurableSet.univ :
    MeasurableSet (Icc a b ×ˢ (univ : Set α)))).lintegral_prod_left' (μ := volume)
  have heq : (fun x => ∫⁻ r in Icc a b, g (r, x)) =
      fun x => ∫⁻ r, (Icc a b ×ˢ (univ : Set α)).indicator g (r, x) := by
    funext x
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    funext r
    by_cases hr : r ∈ Icc a b <;> simp [indicator, hr, mem_prod]
  rw [heq]; exact h

lemma joint_sq {α : Type} (m : MeasurableSpace α) {f : ℝ × α → ℝ}
    (hf : StronglyMeasurable[(borel ℝ).prod m] f) :
    Measurable[(borel ℝ).prod m] (fun p => ‖f p‖ₑ ^ 2) := by
  letI : MeasurableSpace α := m
  have h : StronglyMeasurable f := hf
  exact h.measurable.enorm.pow_const 2

/-- The remaining energy `∫_s^T |Z_r|² dr` of an `𝔽`-progressive `Z` is `𝓕_T`-measurable. -/
lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyProgressive 𝓕 Z)
    (s : ℝ) (T : ℝ≥0) :
    Measurable[𝓕 T] (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) := by
  have he : Measurable[(borel ℝ).prod (𝓕 T), Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : Measurable[(borel ℝ).prod (𝓕 T)]
      (fun p : ℝ × Ω => ‖Z (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    joint_sq (𝓕 T) ((hZ T).comp_measurable he)
  have h := lint_meas (𝓕 T) hj s T
  have heq : (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) =
      fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z (min r.toNNReal T) ω‖ₑ ^ 2 := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  rw [heq]; exact h

/-- **Concatenated sensitivity is admissible** (proof of Proposition 4.2 (ii), Step 1). If
`Z ∈ 𝒜^A_{t₁}` and `t ≤ t₁ ≤ T`, then `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` is in `𝒜^A_t`. -/
theorem concat_AA {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z : ℝ≥0 → Ω → ℝ} (hZ : M.IsAA S t₁ Z) :
    M.IsAA S t (fun r ω => if r < t₁ then 0 else Z r ω) := by
  have := S.isProb
  obtain ⟨hprog, K, hK⟩ := hZ
  refine ⟨fun i => ?_, K, fun s hts hsT A hA => ?_⟩
  · have hZi : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => Z p.1 p.2) :=
      (hprog i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Q23.filt_anti S htt₁ i)))
    have hf : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω _ (S.filt t i))
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) < t₁} :=
      measurableSet_lt (f := fun p : Iic i × Ω => (p.1 : ℝ≥0)) (g := fun _ => t₁) hf measurable_const
    exact StronglyMeasurable.ite hset stronglyMeasurable_const hZi
  · set s' := max s t₁ with hs'
    have hs'T : s' ≤ M.T := max_le hsT ht₁T
    have heq : ∀ ω, ∫⁻ r in Icc (s : ℝ) M.T,
        ‖(fun r ω => if r < t₁ then (0 : ℝ) else Z r ω) r.toNNReal ω‖ₑ ^ 2 =
        ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
      intro ω
      have hsub : Icc (s' : ℝ) M.T ⊆ Icc (s : ℝ) M.T :=
        Icc_subset_Icc_left (by exact_mod_cast le_max_left s t₁)
      rw [← inter_eq_left.2 hsub,
        ← setLIntegral_indicator (measurableSet_Icc : MeasurableSet (Icc (s' : ℝ) M.T))]
      refine setLIntegral_congr_fun (measurableSet_Icc : MeasurableSet (Icc (s : ℝ) M.T))
        (fun r hr => ?_)
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr.1
      by_cases h : r < t₁
      · have h' : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 h
        have hn : r ∉ Icc (s' : ℝ) M.T := fun hm => by
          have : (t₁ : ℝ) ≤ s' := by exact_mod_cast le_max_right s t₁
          linarith [hm.1]
        simp only [if_pos h', indicator_of_notMem hn, enorm_zero]
        norm_num
      · have h' : ¬ r.toNNReal < t₁ := fun hlt => h ((Real.toNNReal_lt_iff_lt_coe hr0).1 hlt)
        have hm : r ∈ Icc (s' : ℝ) M.T := by
          refine ⟨?_, hr.2⟩
          rw [hs', NNReal.coe_max]
          exact max_le hr.1 (not_lt.1 h)
        simp only [if_neg h', indicator_of_mem hm]
    have hYm : Measurable[futσ S t₁]
        (fun ω => ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) :=
      (energy_meas hprog (s' : ℝ) M.T).mono (filt_fut S t₁ M.T) le_rfl
    have h2 := Q42i.indep_bmo (past_le S t₁) (filt_fut S t₁ s') (fut_le S t₁)
      (indep_past_fut S t₁) hYm ENNReal.ofReal_ne_top
      (fun A' hA' => hK s' (le_max_right _ _) hs'T A' hA')
    calc _ = ∫⁻ ω in A, (∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P :=
          lintegral_congr (fun ω => heq ω)
      _ ≤ _ := h2 A (filt_split S htt₁ (le_max_left s t₁) A hA)

end Q42j
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42k

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **The concatenated contract is admissible** (proof of Proposition 4.2 (ii), Step 1, p. 23).
Let `t ≤ t₁ ≤ T`, let `η⁰` be a deterministic, measurable, bounded (`η⁰ ≤ C₀`) payment on `[t, t₁)`
with `f(θ; ·, η⁰)` integrable on `[t, t₁]`, and let `(η, Z) ∈ 𝒜^θ_{t₁, x₁}` with
`x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr` (with continuous version `J¹` of `∫ Z dB`). Then the
concatenation `(η^δ, Z^δ) = (η⁰, 0)` on `[t, t₁)`, `(η, Z)` on `[t₁, T]` is in `𝒜^θ_{t,x}`, with
continuous version `J_s = J¹_{s∨t₁} − J¹_{t₁}` of `∫ Z^δ dB`. -/
theorem concat_InA (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ M.T)
    (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    {η Z J₁ : ℝ≥0 → Ω → ℝ}
    (hA : M.InAWith S θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J₁) :
    M.InAWith S θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
      (fun r ω => if r < t₁ then 0 else Z r ω) (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by
  obtain ⟨⟨hprogη, K, hK⟩, hAA, hSI, hae⟩ := hA
  obtain ⟨K₀, hK₀⟩ := hη₀b
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have ht₁T' : (t₁ : ℝ) ≤ M.T := by exact_mod_cast ht₁T
  refine ⟨⟨fun i => ?_, max K K₀, fun s hts hsT ω => ?_⟩, Q42j.concat_AA M S htt₁ ht₁T hAA,
    Q42h.concat_stochInt M S htt₁ ht₁T hSI, ?_⟩
  · -- progressive measurability
    have hηi : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => η p.1 p.2) :=
      (hprogη i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Q23.filt_anti S htt₁ i)))
    have hfst : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω _ (S.filt t i))
    have h0i : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => η₀ p.1) := (hη₀m.comp hfst).stronglyMeasurable
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) < t₁} :=
      measurableSet_lt (f := fun p : Iic i × Ω => (p.1 : ℝ≥0)) (g := fun _ => t₁) hfst
        measurable_const
    exact StronglyMeasurable.ite hset h0i hηi
  · -- bounds
    by_cases h : s < t₁
    · simp only [if_pos h]
      obtain ⟨h1, h2⟩ := hK₀ s hts h
      exact ⟨le_trans (neg_le_neg (le_max_right K K₀)) h1, h2⟩
    · simp only [if_neg h]
      obtain ⟨h1, h2⟩ := hK s (not_lt.1 h) hsT ω
      exact ⟨le_trans (neg_le_neg (le_max_left K K₀)) h1, h2⟩
  · filter_upwards [hae] with ω ⟨hint, hfwd⟩
    set dc := M.drift θ (fun r ω => if r < t₁ then η₀ r else η r ω)
      (fun r ω => if r < t₁ then 0 else Z r ω) ω with hdc
    have h1 : ∀ r ∈ Ico (t : ℝ) t₁, dc r = M.f θ r (η₀ r.toNNReal) := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr.1
      have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
      simp only [hdc, Model.drift, if_pos hlt]
      rw [L34.H_zero M hM θ ⟨hr0, by linarith [hr.2]⟩, add_zero]
    have h2 : ∀ r ∈ Icc (t₁ : ℝ) M.T, dc r = M.drift θ η Z ω r := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
      have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
      simp only [hdc, Model.drift, if_neg hge]
    have hi1 : IntegrableOn dc (Ico (t : ℝ) t₁) :=
      (h₀.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ico
    have hi2 : IntegrableOn dc (Icc (t₁ : ℝ) M.T) :=
      hint.congr_fun (fun r hr => (h2 r hr).symm) measurableSet_Icc
    refine ⟨?_, ?_⟩
    · rw [← Ico_union_Icc_eq_Icc htt₁' ht₁T']
      exact hi1.union hi2
    · have hJ : (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) t₁ ω =
          (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) t ω := by
        simp only [max_self, max_eq_right htt₁]
      rw [Q42f.concat_fwd M θ hM t t₁ htt₁ x η₀ η Z _ ω h₀ hJ M.T ht₁T le_rfl hint]
      rw [← hfwd]
      simp only [Model.fwd, max_self, max_eq_left ht₁T, sub_self, sub_zero]

end Q42k
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42l

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Value of the concatenated contract** (proof of Proposition 4.2 (ii), Step 1, p. 23). Let
`t ≤ t₁ ≤ T`, let `η⁰` be a deterministic bounded measurable payment on `[t, t₁)` keeping the
deterministic utility `x − ∫_t^s f(θ; r, η⁰_r) dr` strictly above `L̲^θ_s` for `s ∈ [t, t₁)`, and let
`x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr`. If `v` is the principal's value (with new-hire value `g`) of a
contract `(η, Z) ∈ 𝒜^θ_{t₁, x₁}`, then `v − ∫_t^{t₁} η⁰_r dr` is the value of the concatenated
contract `(η^δ, Z^δ) ∈ 𝒜^θ_{t,x}`: `J(θ; t₁, x₁, η, Z) − J(θ; t, x, η^δ, Z^δ) = ∫_t^{t₁} η⁰_r dr`. -/
theorem step1_value (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) (g : ℝ → ℝ) (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hpath : ∀ s : ℝ≥0, t ≤ s → s < t₁ →
      M.Lund θ s < x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal))
    {v : ℝ}
    (hv : v ∈ M.valSetWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal))) :
    v - ∫ r in Icc (t : ℝ) t₁, η₀ r.toNNReal ∈ M.valSetWith S g θ t x := by
  have hPprob := S.isProb
  obtain ⟨η, Z, J, I, hA, hI, hint, hpay, rfl⟩ := hv
  set x₁ := x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal) with hx₁
  set ηδ : ℝ≥0 → Ω → ℝ := fun r ω => if r < t₁ then η₀ r else η r ω with hηδ
  set Zδ : ℝ≥0 → Ω → ℝ := fun r ω => if r < t₁ then 0 else Z r ω with hZδ
  set Jδ : ℝ≥0 → Ω → ℝ := fun s ω => J (max s t₁) ω - J t₁ ω with hJδ
  have hAδ : M.InAWith S θ t x ηδ Zδ Jδ := Q42k.concat_InA M θ hM S htt₁ ht₁T x η₀ hη₀m hη₀b h₀ hA
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have ht₁T' : (t₁ : ℝ) ≤ M.T := by exact_mod_cast ht₁T
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  obtain ⟨K₀, hK₀⟩ := hη₀b
  -- `η⁰` is integrable on `[t, t₁]`
  have hη₀i : IntegrableOn (fun r : ℝ => η₀ r.toNNReal) (Icc (t : ℝ) t₁) := by
    rw [integrableOn_Icc_iff_integrableOn_Ico]
    refine Measure.integrableOn_of_bounded (M := max K₀ |M.C₀|) (by simp)
      (hη₀m.comp measurable_real_toNNReal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr0 : 0 ≤ r := ht0.trans hr.1
    have h1 : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1
    have h2 : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
    obtain ⟨hl, hu⟩ := hK₀ _ h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left K₀ |M.C₀|]
    · linarith [le_abs_self M.C₀, le_max_right K₀ |M.C₀|]
  -- the effort of `Z^δ`
  have hαeq : startAt t (M.alpha (fun _ _ => θ) Zδ) = startAt t₁ (M.alpha (fun _ _ => θ) Z) := by
    funext s ω
    simp only [startAt, Model.alpha, hZδ]
    by_cases h : t₁ ≤ s
    · rw [if_pos (htt₁.trans h), if_neg (not_lt.2 h), if_pos h]
    · rw [if_neg h]
      have hlt : s < t₁ := not_le.1 h
      simp only [if_pos hlt]
      split_ifs with h1
      · have hs : ((s : ℝ)) ∈ Icc (0 : ℝ) M.T :=
          ⟨NNReal.coe_nonneg s, by exact_mod_cast (hlt.le.trans ht₁T)⟩
        exact L34.Ih_zero M hM θ hs
      · rfl
  have hIδ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Zδ)) I := by
    rw [hαeq]; exact Q23.ito_mono (fun s => Q23.filt_anti S htt₁ s) hI
  -- the Girsanov measures agree
  have hsq : ∀ ω, ∫ r in Icc (t : ℝ) M.T, (M.alpha (fun _ _ => θ) Zδ r.toNNReal ω) ^ 2 =
      ∫ r in Icc (t₁ : ℝ) M.T, (M.alpha (fun _ _ => θ) Z r.toNNReal ω) ^ 2 := by
    intro ω
    have hsub : Icc (t₁ : ℝ) M.T ⊆ Icc (t : ℝ) M.T := Icc_subset_Icc_left htt₁'
    rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    have hr0 : 0 ≤ r := ht0.trans hr.1
    simp only [Model.alpha, hZδ]
    by_cases h : r < t₁
    · have h' : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 h
      have hn : r ∉ Icc (t₁ : ℝ) M.T := fun hm => absurd hm.1 (not_le.2 h)
      rw [if_pos h', indicator_of_notMem hn, Real.coe_toNNReal _ hr0,
        L34.Ih_zero M hM θ ⟨hr0, hr.2⟩]
      ring
    · have h' : ¬ r.toNNReal < t₁ := fun hlt => h ((Real.toNNReal_lt_iff_lt_coe hr0).1 hlt)
      rw [if_neg h', indicator_of_mem (show r ∈ Icc (t₁ : ℝ) M.T from ⟨not_lt.1 h, hr.2⟩)]
  have hIflat : I t₁ =ᵐ[S.P] I t :=
    Q42g.ito_flat S htt₁ ht₁T hI (fun r ω _ hr => by
      simp only [startAt]; rw [if_neg (not_le.2 hr)])
  have hQ : M.girsanov S t (M.alpha (fun _ _ => θ) Zδ) I =
      M.girsanov S t₁ (M.alpha (fun _ _ => θ) Z) I := by
    simp only [Model.girsanov]
    refine withDensity_congr_ae ?_
    filter_upwards [hIflat] with ω hω
    rw [hsq ω, hω]
  -- `ℙ^{θ,Z}` is a probability measure
  obtain ⟨hηp, -⟩ := id hA.1
  obtain ⟨⟨hZp, Kz, hZb⟩, ⟨hJito, -⟩, hae⟩ := hA.2
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t₁ ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t₁ s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t₁ ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t₁ (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t₁ M.T ht₁T Z _ J I K' hZK hαZ hJito hI).1
  set Q := M.girsanov S t₁ (M.alpha (fun _ _ => θ) Z) I with hQdef
  have hac : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  -- the quitting times agree
  have hτ : ∀ᵐ ω ∂S.P, M.hitTime θ t x ηδ Zδ Jδ ω = M.hitTime θ t₁ x₁ η Z J ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨hdr, -⟩ := hω
    have hJ : Jδ t₁ ω = Jδ t ω := by
      simp only [hJδ, max_self, max_eq_right htt₁]
    refine Q42f.concat_hit M t t₁ htt₁ _ _ ω (fun s hts hst => ?_) (fun s hs hsT => ?_)
    · -- before `t₁` the utility is deterministic and above the lower barrier
      have hfwd : M.fwd θ t x ηδ Zδ Jδ s ω = x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal) := by
        simp only [Model.fwd, hJδ, max_eq_right hst.le, max_eq_right htt₁, sub_self, add_zero]
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
        have hr0 : 0 ≤ r := ht0.trans hr.1
        have hrs : r < t₁ := lt_of_le_of_lt hr.2 (by exact_mod_cast hst)
        have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hrs
        simp only [Model.drift, hηδ, hZδ, if_pos hlt]
        rw [L34.H_zero M hM θ ⟨hr0, by linarith⟩, add_zero]
      show 0 < M.fwd θ t x ηδ Zδ Jδ s ω - M.Lund θ s
      rw [hfwd]; linarith [hpath s hts hst]
    · -- after `t₁` the two utilities agree
      show M.fwd θ t x ηδ Zδ Jδ s ω - M.Lund θ s = M.fwd θ t₁ x₁ η Z J s ω - M.Lund θ s
      have hs' : (t₁ : ℝ) ≤ s := by exact_mod_cast hs
      have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
      rw [Q42f.concat_fwd M θ hM t t₁ htt₁ x η₀ η Z Jδ ω h₀ hJ s hs hsT
        (hdr.mono_set (Icc_subset_Icc_right hsT'))]
      simp only [Model.fwd, hJδ, max_eq_left hs, max_self, sub_self, sub_zero]
      rfl
  -- the payoffs differ by `∫ η⁰`
  set c := ∫ r in Icc (t : ℝ) t₁, η₀ r.toNNReal with hc
  set pay₁ : Ω → ℝ := fun ω => (∫ r in Icc (t₁ : ℝ) (M.hitTime θ t₁ x₁ η Z J ω),
      (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
      + (if M.hitTime θ t₁ x₁ η Z J ω < M.T then g (M.hitTime θ t₁ x₁ η Z J ω) else 0) with hpay₁
  have hpayeq : ∀ᵐ ω ∂S.P, ((∫ r in Icc (t : ℝ) (M.hitTime θ t x ηδ Zδ Jδ ω),
        (M.Ih θ r (Zδ r.toNNReal ω) - ηδ r.toNNReal ω))
      + (if M.hitTime θ t x ηδ Zδ Jδ ω < M.T then g (M.hitTime θ t x ηδ Zδ Jδ ω) else 0))
      = pay₁ ω - c := by
    filter_upwards [hτ, hint] with ω hτω hintω
    rw [hτω]
    set τ := M.hitTime θ t₁ x₁ η Z J ω with hτdef
    have hτ1 : t₁ ≤ τ := le_hittingBtwn ht₁T ω
    have hτT : τ ≤ M.T := hittingBtwn_le ω
    have hτ1' : (t₁ : ℝ) ≤ τ := by exact_mod_cast hτ1
    have hτT' : (τ : ℝ) ≤ M.T := by exact_mod_cast hτT
    set k : ℝ → ℝ := fun r => M.Ih θ r (Zδ r.toNNReal ω) - ηδ r.toNNReal ω with hk
    have hk1 : ∀ r ∈ Ico (t : ℝ) t₁, k r = - η₀ r.toNNReal := by
      intro r hr
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
      simp only [hk, hZδ, hηδ, if_pos hlt]
      rw [L34.Ih_zero M hM θ ⟨hr0, by linarith [hr.2]⟩]; ring
    have hk2 : ∀ r ∈ Icc (t₁ : ℝ) τ, k r = M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω := by
      intro r hr
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
      have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
      simp only [hk, hZδ, hηδ, if_neg hge]
    have hi1 : IntegrableOn k (Ico (t : ℝ) t₁) :=
      (hη₀i.neg.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => (hk1 r hr).symm)
        measurableSet_Ico
    have hi2 : IntegrableOn k (Icc (t₁ : ℝ) τ) :=
      (hintω.mono_set (Icc_subset_Icc_right hτT')).congr_fun (fun r hr => (hk2 r hr).symm)
        measurableSet_Icc
    have hsplit : ∫ r in Icc (t : ℝ) τ, k r = (∫ r in Ico (t : ℝ) t₁, k r) + ∫ r in Icc (t₁ : ℝ) τ, k r := by
      rw [← Ico_union_Icc_eq_Icc htt₁' hτ1']
      exact setIntegral_union (Set.disjoint_left.2 fun a ha hb => absurd hb.1 (not_le.2 ha.2))
        measurableSet_Icc hi1 hi2
    have he1 : ∫ r in Ico (t : ℝ) t₁, k r = - c := by
      rw [setIntegral_congr_fun measurableSet_Ico hk1, integral_neg, hc,
        integral_Icc_eq_integral_Ico]
    have he2 : ∫ r in Icc (t₁ : ℝ) τ, k r =
        ∫ r in Icc (t₁ : ℝ) τ, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω) :=
      setIntegral_congr_fun measurableSet_Icc hk2
    show (∫ r in Icc (t : ℝ) τ, k r) + _ = pay₁ ω - c
    rw [hsplit, he1, he2]
    simp only [hpay₁, ← hτdef]
    ring
  refine ⟨ηδ, Zδ, Jδ, I, hAδ, hIδ, ?_, ?_, ?_⟩
  · -- integrability of the running reward
    filter_upwards [hint] with ω hintω
    set k : ℝ → ℝ := fun r => M.Ih θ r (Zδ r.toNNReal ω) - ηδ r.toNNReal ω with hk
    have hi1 : IntegrableOn k (Ico (t : ℝ) t₁) := by
      refine (hη₀i.neg.mono_set Ico_subset_Icc_self).congr_fun (fun r hr => ?_) measurableSet_Ico
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hlt : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
      simp only [hk, hZδ, hηδ, if_pos hlt]
      rw [L34.Ih_zero M hM θ ⟨hr0, by linarith [hr.2]⟩]; simp
    have hi2 : IntegrableOn k (Icc (t₁ : ℝ) M.T) := by
      refine hintω.congr_fun (fun r hr => ?_) measurableSet_Icc
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
      have hge : ¬ r.toNNReal < t₁ := not_lt.2 ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
      simp only [hk, hZδ, hηδ, if_neg hge]
    rw [← Ico_union_Icc_eq_Icc htt₁' ht₁T']
    exact hi1.union hi2
  · -- integrability of the payoff
    rw [hQ]
    exact (hpay.sub (integrable_const c)).congr (hac.ae_le (hpayeq.mono fun ω h => h.symm))
  · -- the value
    rw [hQ, integral_congr_ae (hac.ae_le hpayeq), integral_sub hpay (integrable_const c),
      integral_const, probReal_univ, one_smul]

end Q42l
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42m

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Prop 4.2 (ii), Step 1, value estimate** (p. 23–24). With `η⁰ ≤ C₀` the deterministic payment
on `[t, t₁)` keeping the utility above `L̲^θ`, and `x₁ = x − ∫_t^{t₁} f(θ; r, η⁰_r) dr`,
`u_g(θ; t₁, x₁) − u_g(θ; t, x) ≤ ∫_t^{t₁} η⁰ ≤ C₀ (t₁ − t)`. -/
theorem step1_sup (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) (g : ℝ → ℝ) (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hpath : ∀ s : ℝ≥0, t ≤ s → s < t₁ →
      M.Lund θ s < x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal))
    (hbdd : BddAbove (M.valSetWith S g θ t x))
    (hne : (M.valSetWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal))).Nonempty) :
    M.uWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) - M.uWith S g θ t x
      ≤ M.C₀ * ((t₁ : ℝ) - t) := by
  obtain ⟨K₀, hK₀⟩ := hη₀b
  have htt₁' : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  set c := ∫ r in Icc (t : ℝ) t₁, η₀ r.toNNReal with hc
  -- `∫ η⁰ ≤ C₀ (t₁ − t)`
  have hcle : c ≤ M.C₀ * ((t₁ : ℝ) - t) := by
    have hle : ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) t₁)), η₀ r.toNNReal ≤ M.C₀ := by
      have hnull : ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) t₁)), r ≠ (t₁ : ℝ) := by
        refine ae_restrict_of_ae ?_
        exact (measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton)).mono fun r hr => hr
      filter_upwards [hnull, ae_restrict_mem measurableSet_Icc] with r hr1 hr2
      have hr0 : 0 ≤ r := ht0.trans hr2.1
      exact (hK₀ _ ((Real.le_toNNReal_iff_coe_le hr0).2 hr2.1)
        ((Real.toNNReal_lt_iff_lt_coe hr0).2 (lt_of_le_of_ne hr2.2 hr1))).2
    have hη₀i : IntegrableOn (fun r : ℝ => η₀ r.toNNReal) (Icc (t : ℝ) t₁) := by
      rw [integrableOn_Icc_iff_integrableOn_Ico]
      refine Measure.integrableOn_of_bounded (M := max K₀ |M.C₀|) (by simp)
        (hη₀m.comp measurable_real_toNNReal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have h1 : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1
      have h2 : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr.2
      obtain ⟨hl, hu⟩ := hK₀ _ h1 h2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_max_left K₀ |M.C₀|]
      · linarith [le_abs_self M.C₀, le_max_right K₀ |M.C₀|]
    calc c ≤ ∫ _ in Icc (t : ℝ) t₁, M.C₀ :=
          integral_mono_ae hη₀i (integrable_const _) hle
      _ = M.C₀ * ((t₁ : ℝ) - t) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le htt₁', smul_eq_mul, mul_comm]
  -- every value at `(t₁, x₁)`, shifted by `−c`, is a value at `(t, x)`
  have hut : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  have hut₁ : ((t₁ : ℝ)).toNNReal = t₁ := Real.toNNReal_coe
  simp only [Model.uWith, hut, hut₁]
  have hsup : sSup (M.valSetWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)))
      ≤ sSup (M.valSetWith S g θ t x) + c := by
    refine csSup_le hne fun v hv => ?_
    have := le_csSup hbdd (Q42l.step1_value M θ hM S htt₁ ht₁T g x η₀ hη₀m ⟨K₀, hK₀⟩ h₀ hpath hv)
    linarith
  linarith

end Q42m
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The payment rate of Step 1: `I^f(θ; r, −κ)` up to `t̄`, then `C₀`. -/
noncomputable def eta0 (κ tb r : ℝ) : ℝ := if r ≤ tb then M.If θ r (-κ) else M.C₀

lemma f_eta0_le (hM : M.A22) {κ tb r : ℝ} (hκ : M.Λ₀ ≤ κ) (hr : r ∈ Icc (0:ℝ) M.T)
    (hrt : r ≤ tb) : M.f θ r (eta0 M θ κ tb r) = -κ := by
  have hy : -κ ≤ M.f θ r M.C₀ := by have := hM.f_C₀_ge θ r hr; linarith
  simp only [eta0, if_pos hrt]
  exact (L34.If_spec M hM θ hr hy).2

lemma f_eta0_gt {κ tb r : ℝ} (hrt : tb < r) : M.f θ r (eta0 M θ κ tb r) = M.f θ r M.C₀ := by
  simp only [eta0, if_neg (not_le.2 hrt)]

lemma eta0_bounds (hM : M.A22) {κ tb r : ℝ} (hκ : M.Λ₀ ≤ κ) (hr : r ∈ Icc (0:ℝ) M.T) :
    M.C₀ - M.Λ₀ * κ ≤ eta0 M θ κ tb r ∧ eta0 M θ κ tb r ≤ M.C₀ := by
  have hΛ := L34.Λ₀_pos M hM
  have hκ0 : 0 ≤ κ := le_trans hΛ.le hκ
  unfold eta0
  split_ifs
  · have hy : -κ ≤ M.f θ r M.C₀ := by have := hM.f_C₀_ge θ r hr; linarith
    obtain ⟨h1, h2⟩ := L34.If_spec M hM θ hr hy
    have h3 := L25.C₀_sub_le M θ hM hr h1
    rw [h2] at h3
    have h4 := hM.f_le θ r hr M.C₀ le_rfl
    have h5 : -1 / M.Λ₀ ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.2 (by positivity)
    refine ⟨?_, h1⟩
    nlinarith
  · constructor
    · nlinarith
    · exact le_rfl

/-- The integral of the drift along the Step 1 contract. -/
lemma int_eta0 (hM : M.A22) {κ t0 tb s : ℝ} (hκ : M.Λ₀ ≤ κ) (ht0 : 0 ≤ t0) (htb : t0 ≤ tb)
    (hts : t0 ≤ s) (hsT : s ≤ M.T) (htbT : tb ≤ M.T) :
    ∫ r in t0..s, M.f θ r (eta0 M θ κ tb r) =
      if s ≤ tb then -κ * (s - t0) else -κ * (tb - t0) - (M.Lbar θ s - M.Lbar θ tb) := by
  split_ifs with hstb
  · rw [intervalIntegral.integral_of_le hts]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -κ) fun r hr =>
      f_eta0_le M θ hM hκ ⟨ht0.trans hr.1.le, hr.2.trans hsT⟩ (hr.2.trans hstb)]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hts, smul_eq_mul]
    ring
  · push_neg at hstb
    have h1 : IntervalIntegrable (fun r => M.f θ r (eta0 M θ κ tb r)) volume t0 tb := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htb]
      refine (integrableOn_const measure_Ioc_lt_top.ne (C := -κ)).congr_fun
        (fun r hr => (f_eta0_le M θ hM hκ ⟨ht0.trans hr.1.le, hr.2.trans htbT⟩ hr.2).symm)
        measurableSet_Ioc
    have h2 : IntervalIntegrable (fun r => M.f θ r (eta0 M θ κ tb r)) volume tb s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hstb.le]
      refine ((L34.intOn_fC₀ M θ hM (ht0.trans htb) hsT).mono_set Ioc_subset_Icc_self).congr_fun
        (fun r hr => (f_eta0_gt M θ hr.1).symm) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have e1 : ∫ r in t0..tb, M.f θ r (eta0 M θ κ tb r) = -κ * (tb - t0) := by
      rw [intervalIntegral.integral_of_le htb]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -κ) fun r hr =>
        f_eta0_le M θ hM hκ ⟨ht0.trans hr.1.le, hr.2.trans htbT⟩ hr.2]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le htb, smul_eq_mul]
      ring
    have e2 : ∫ r in tb..s, M.f θ r (eta0 M θ κ tb r) = -(M.Lbar θ s - M.Lbar θ tb) := by
      rw [LB.Lbar_sub M hM θ (ht0.trans htb) hstb.le hsT, neg_neg,
        intervalIntegral.integral_of_le hstb.le, intervalIntegral.integral_of_le hstb.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => f_eta0_gt M θ hr.1
    rw [e1, e2]; ring

/-- **Step 1 of the proof of Proposition 4.2 (ii).** Starting from `L̲^θ_{t₀} < x ≤ L̄^θ_{t₀}`, the
deterministic contract `(η⁰, 0)` with `η⁰ = I^f(θ; ·, −κ)` on `[t₀, t̄]` and `η⁰ = C₀` on
`(t̄, t₀ + δ]` (`t̄` the first time `x + κ (s − t₀)` reaches `L̄^θ_s`, capped at `t₀ + δ`) keeps
`L̲^θ_s < X_s ≤ L̄^θ_s` on `[t₀, t₀ + δ]`, and `0 ≤ X_{t₀+δ} − x ≤ (κ + Λ₀) δ`. -/
theorem step1 (hM : M.A22) (h31 : M.A31) {t0 δ κ x : ℝ} (ht0 : 0 ≤ t0) (hδ : 0 ≤ δ)
    (htδ : t0 + δ ≤ M.T) (hκ1 : M.Λ₁ ≤ κ) (hκ0 : M.Λ₀ ≤ κ)
    (hx1 : M.Lund θ t0 < x) (hx2 : x ≤ M.Lbar θ t0) :
    ∃ tb ∈ Icc t0 (t0 + δ),
      (∀ r ∈ Icc t0 (t0 + δ), M.C₀ - M.Λ₀ * κ ≤ eta0 M θ κ tb r ∧ eta0 M θ κ tb r ≤ M.C₀) ∧
      (∀ s ∈ Icc t0 (t0 + δ),
        M.Lund θ s < x - ∫ r in t0..s, M.f θ r (eta0 M θ κ tb r) ∧
        x - ∫ r in t0..s, M.f θ r (eta0 M θ κ tb r) ≤ M.Lbar θ s) ∧
      0 ≤ (x - ∫ r in t0..(t0 + δ), M.f θ r (eta0 M θ κ tb r)) - x ∧
      (x - ∫ r in t0..(t0 + δ), M.f θ r (eta0 M θ κ tb r)) - x ≤ (κ + M.Λ₀) * δ := by
  classical
  have hΛ := L34.Λ₀_pos M hM
  have hκpos : 0 < κ := lt_of_lt_of_le hΛ hκ0
  set G : ℝ → ℝ := fun s => M.Lbar θ s - x - κ * (s - t0) with hG
  -- continuity of `G` on `[t₀, T]`
  have hLc : ContinuousOn (fun s => M.Lbar θ s) (Icc t0 M.T) := by
    have hi : IntegrableOn (fun r => M.f θ r M.C₀) (uIcc t0 M.T) := by
      rw [uIcc_of_le (by linarith)]; exact L34.intOn_fC₀ M θ hM ht0 le_rfl
    have hprim := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le (by linarith)] at hprim
    have heq : EqOn (fun s => M.Lbar θ s)
        (fun s => M.Lbar θ t0 - ∫ r in t0..s, M.f θ r M.C₀) (Icc t0 M.T) := by
      intro s hs
      simp only
      have := LB.Lbar_sub M hM θ ht0 hs.1 hs.2
      linarith
    exact (continuousOn_const.sub hprim).congr heq
  have hGc : ContinuousOn G (Icc t0 (t0 + δ)) :=
    ((hLc.mono (Icc_subset_Icc le_rfl htδ)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)
  have hG0 : 0 ≤ G t0 := by simp only [hG]; linarith
  set S : Set ℝ := Icc t0 (t0 + δ) ∩ G ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- choice of `t̄`
  have hbdd : BddBelow S := ⟨t0, fun s hs => hs.1.1⟩
  obtain ⟨tb, htb, hpos, hnn, hzero⟩ : ∃ tb ∈ Icc t0 (t0 + δ),
      (∀ s ∈ Icc t0 (t0 + δ), s < tb → 0 < G s) ∧ 0 ≤ G tb ∧ (tb < t0 + δ → G tb = 0) := by
    by_cases hne : S.Nonempty
    · have hmem : sInf S ∈ S := hSc.csInf_mem hne hbdd
      have hz : G (sInf S) = 0 := by
        have hle : G (sInf S) ≤ 0 := hmem.2
        obtain ⟨c, hc, hGc0⟩ := intermediate_value_Icc' hmem.1.1
          (hGc.mono (Icc_subset_Icc le_rfl hmem.1.2)) ⟨hle, hG0⟩
        have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans hmem.1.2⟩, by simp [hGc0]⟩
        have := csInf_le hbdd hcS
        have hceq : c = sInf S := le_antisymm hc.2 this
        rw [← hceq, hGc0]
      refine ⟨sInf S, hmem.1, fun s hs hlt => ?_, hz.ge, fun _ => hz⟩
      by_contra hle
      push_neg at hle
      exact absurd (csInf_le hbdd ⟨hs, hle⟩) (not_le.2 hlt)
    · have hpos' : ∀ s ∈ Icc t0 (t0 + δ), 0 < G s := by
        intro s hs
        by_contra hle
        push_neg at hle
        exact hne ⟨s, hs, hle⟩
      exact ⟨t0 + δ, ⟨by linarith, le_rfl⟩, fun s hs _ => hpos' s hs,
        (hpos' _ ⟨by linarith, le_rfl⟩).le, fun h => absurd h (lt_irrefl _)⟩
  have htbT : tb ≤ M.T := htb.2.trans htδ
  -- `G ≥ 0` up to `t̄`
  have hGnn : ∀ s ∈ Icc t0 (t0 + δ), s ≤ tb → 0 ≤ G s := by
    intro s hs hstb
    rcases hstb.lt_or_eq with hlt | heq
    · exact (hpos s hs hlt).le
    · rw [heq]; exact hnn
  refine ⟨tb, htb, fun r hr => eta0_bounds M θ hM hκ0 ⟨ht0.trans hr.1, hr.2.trans htδ⟩, ?_, ?_⟩
  · intro s hs
    have hsT : s ≤ M.T := hs.2.trans htδ
    rw [int_eta0 M θ hM hκ0 ht0 htb.1 hs.1 hsT htbT]
    split_ifs with hstb
    · -- before `t̄`: `X_s = x + κ (s − t₀)`
      have hGs := hGnn s hs hstb
      have hlip := h31.Lund_lip θ s ⟨ht0.trans hs.1, hsT⟩ t0 ⟨ht0, htδ.trans' (by linarith)⟩
      rw [abs_of_nonneg (by linarith [hs.1] : (0:ℝ) ≤ s - t0)] at hlip
      have hΛ1 := h31.Λ₁_pos
      constructor
      · have h1 := (abs_le.1 hlip).2
        nlinarith [hs.1]
      · simp only [hG] at hGs; linarith
    · -- after `t̄`: `X_s = L̄^θ_s`
      push_neg at hstb
      have htbd : tb < t0 + δ := lt_of_lt_of_le hstb hs.2
      have hz := hzero htbd
      simp only [hG] at hz
      have hs0 : s ∈ Icc (0:ℝ) M.T := ⟨ht0.trans hs.1, hsT⟩
      have hR := (h31.a27.R_bounds θ s hs0).2
      have hc := h31.c_ge θ s hs0
      have : 0 < 1 / M.Λ₀ := by positivity
      constructor
      · simp only [Model.Lund]; nlinarith
      · nlinarith
  · have hsT : t0 + δ ≤ M.T := htδ
    rw [int_eta0 M θ hM hκ0 ht0 htb.1 (by linarith) hsT htbT]
    split_ifs with hstb
    · constructor <;> nlinarith
    · push_neg at hstb
      have hbl := LB.Lbar_bilip M hM θ (ht0.trans htb.1) hstb.le hsT
      have h1 : 0 ≤ (t0 + δ - tb) / M.Λ₀ := div_nonneg (by linarith) hΛ.le
      constructor
      · nlinarith [htb.1]
      · nlinarith [htb.1, htb.2]

end Q42b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42n

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eta0_meas (hM : M.A22) {κ tb : ℝ} (hκ : M.Λ₀ ≤ κ) (htbT : tb ≤ M.T) :
    Measurable (fun r : ℝ≥0 => Q42b.eta0 M θ κ tb r) := by
  apply measurable_of_Iic
  intro a
  have key : (fun r : ℝ≥0 => Q42b.eta0 M θ κ tb r) ⁻¹' Iic a =
      ((fun r : ℝ≥0 => (r : ℝ)) ⁻¹' (Icc (0 : ℝ) tb ∩ {s | M.If θ s (-κ) ≤ a})) ∪
      ((fun r : ℝ≥0 => (r : ℝ)) ⁻¹' ({s : ℝ | tb < s} ∩ {_s | M.C₀ ≤ a})) := by
    ext r
    have hr0 : (0 : ℝ) ≤ r := r.2
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Icc, mem_setOf_eq,
      Q42b.eta0]
    split_ifs with h
    · constructor
      · intro ha; exact Or.inl ⟨⟨hr0, h⟩, ha⟩
      · rintro (⟨-, ha⟩ | ⟨hlt, -⟩)
        · exact ha
        · exact absurd h (not_le.2 hlt)
    · constructor
      · intro ha; exact Or.inr ⟨not_le.1 h, ha⟩
      · rintro (⟨⟨-, hle⟩, -⟩ | ⟨-, ha⟩)
        · exact absurd hle h
        · exact ha
  rw [key]
  refine MeasurableSet.union (measurable_coe_nnreal_real ?_) (measurable_coe_nnreal_real ?_)
  · refine L34.If_measSet M θ hM _ measurableSet_Icc ?_ (fun _ => -κ) measurable_const ?_ a
    · intro s hs; exact ⟨hs.1, hs.2.trans htbT⟩
    · intro s hs
      have := hM.f_C₀_ge θ s ⟨hs.1, hs.2.trans htbT⟩
      linarith
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])

/-- **Proposition 4.2 (ii), Step 1** (pp. 23–24). Let `t + δ ≤ T` and `L̲^θ_t < x ≤ L̄^θ_t`. There is
`x_δ` with `0 ≤ x_δ − x ≤ (κ + Λ₀) δ`, `κ = max(Λ₁, Λ₀)`, such that for every new-hire value `g`,
`u_g(θ; t + δ, x_δ) − u_g(θ; t, x) ≤ C₀ δ` (whenever the values at `(t, x)` are bounded above and those
at `(t + δ, x_δ)` exist). -/
theorem step1_full (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0}
    (htδ : (t : ℝ) + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ xδ : ℝ, 0 ≤ xδ - x ∧ xδ - x ≤ (max M.Λ₁ M.Λ₀ + M.Λ₀) * δ ∧
      ∀ g : ℝ → ℝ, BddAbove (M.valSetWith S g θ t x) →
        (M.valSetWith S g θ (t + δ) xδ).Nonempty →
        M.uWith S g θ ((t + δ : ℝ≥0) : ℝ) xδ - M.uWith S g θ t x ≤ M.C₀ * δ := by
  set κ := max M.Λ₁ M.Λ₀ with hκ
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hδ0 : (0 : ℝ) ≤ δ := δ.2
  obtain ⟨tb, htb, hb, hpathb, hx0, hxδ⟩ :=
    Q42b.step1 M θ hM h31 ht0 hδ0 htδ (le_max_left _ _) (le_max_right _ _) hx1 hx2
  set t₁ : ℝ≥0 := t + δ with ht₁
  have ht₁c : ((t₁ : ℝ≥0) : ℝ) = t + δ := by simp [ht₁]
  have htt₁ : t ≤ t₁ := le_add_of_nonneg_right δ.2
  have ht₁T : t₁ ≤ M.T := by rw [← NNReal.coe_le_coe, ht₁c]; exact htδ
  set η₀ : ℝ≥0 → ℝ := fun r => Q42b.eta0 M θ κ tb r with hη₀
  have htbT : tb ≤ M.T := htb.2.trans htδ
  have hη₀m : Measurable η₀ := eta0_meas M θ hM (le_max_right _ _) htbT
  -- `η⁰(r.toNNReal) = η⁰(r)` for `r ≥ 0`
  have hη₀r : ∀ r : ℝ, 0 ≤ r → η₀ r.toNNReal = Q42b.eta0 M θ κ tb r := by
    intro r hr; simp only [hη₀, Real.coe_toNNReal _ hr]
  -- the integral of `f(η⁰)` as an interval integral
  have hint_eq : ∀ s : ℝ, (t : ℝ) ≤ s →
      ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal) =
        ∫ r in (t : ℝ)..s, M.f θ r (Q42b.eta0 M θ κ tb r) := by
    intro s hs
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
    simp only [hη₀r r (ht0.trans hr.1.le)]
  have h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁) := by
    rw [ht₁c, ← Icc_union_Ioc_eq_Icc htb.1 htb.2]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (by simp) (C := -κ)).congr_fun (fun r hr => ?_) measurableSet_Icc
      have hr0 : 0 ≤ r := ht0.trans hr.1
      rw [hη₀r r hr0, Q42b.f_eta0_le M θ hM (le_max_right _ _) ⟨hr0, hr.2.trans htbT⟩ hr.2]
    · refine ((L34.intOn_fC₀ M θ hM ht0 htδ).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left htb.1))).congr_fun (fun r hr => ?_)
        measurableSet_Ioc
      have hr0 : 0 ≤ r := ht0.trans (htb.1.trans hr.1.le)
      rw [hη₀r r hr0, Q42b.f_eta0_gt M θ hr.1]
  have hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀ := by
    refine ⟨-(M.C₀ - M.Λ₀ * κ), fun r htr hrt => ?_⟩
    have hr : (r : ℝ) ∈ Icc (t : ℝ) (t + δ) :=
      ⟨by exact_mod_cast htr, by rw [← ht₁c]; exact_mod_cast hrt.le⟩
    obtain ⟨h1, h2⟩ := hb r hr
    exact ⟨by simpa using h1, h2⟩
  have hpath : ∀ s : ℝ≥0, t ≤ s → s < t₁ →
      M.Lund θ s < x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal) := by
    intro s hts hst
    have hs : (s : ℝ) ∈ Icc (t : ℝ) (t + δ) :=
      ⟨by exact_mod_cast hts, by rw [← ht₁c]; exact_mod_cast hst.le⟩
    rw [hint_eq s hs.1]
    exact (hpathb s hs).1
  have hxeq : x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal) =
      x - ∫ r in (t : ℝ)..(t + δ), M.f θ r (Q42b.eta0 M θ κ tb r) := by
    rw [ht₁c, hint_eq _ (by linarith)]
  refine ⟨x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal), ?_, ?_, fun g hbdd hne => ?_⟩
  · rw [hxeq]; exact hx0
  · rw [hxeq]; exact hxδ
  · have := Q42m.step1_sup M θ hM S htt₁ ht₁T g x η₀ hη₀m hη₀b h₀ hpath hbdd hne
    calc _ ≤ M.C₀ * ((t₁ : ℝ) - t) := this
      _ = M.C₀ * δ := by rw [ht₁c]; ring

end Q42n
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0}
    (htδ : (t : ℝ) + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ xδ : ℝ, 0 ≤ xδ - x ∧ xδ - x ≤ (max M.Λ₁ M.Λ₀ + M.Λ₀) * δ ∧
      ∀ g : ℝ → ℝ, BddAbove (M.valSetWith S g θ t x) →
        (M.valSetWith S g θ (t + δ) xδ).Nonempty →
        M.uWith S g θ ((t + δ : ℝ≥0) : ℝ) xδ - M.uWith S g θ t x ≤ M.C₀ * δ :=
  DynPrincipalAgent.HJB.Q42n.step1_full M θ hM h31 S htδ hx1 hx2
