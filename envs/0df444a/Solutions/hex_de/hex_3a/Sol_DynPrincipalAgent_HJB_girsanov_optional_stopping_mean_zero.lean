-- Prove2me | solution 1 for DynPrincipalAgent.HJB.girsanov_optional_stopping_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:11:16.432293+00:00
-- url     : https://prove2.me/submissions/374cbd57-9c9b-4aad-add0-6a63b6492c8b

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_d8.hex_80.Thm_DynPrincipalAgent_HJB_eq_4_17_path_bound
import Theorems.hex_d1.hex_4b.Thm_DynPrincipalAgent_HJB_girsanov_stopped_contract_bmo
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Theorems.hex_50.hex_24.Thm_DynPrincipalAgent_HJB_quitting_time_optional_version
import Theorems.hex_8b.hex_1f.Thm_DynPrincipalAgent_HJB_ito_stopped_continuous_version_optional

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
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q417o

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ito_congr {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H H' J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hH' : IsStronglyProgressive 𝓕 H')
    (hae : ∀ ω, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H' r.toNNReal ω = H r.toNNReal ω) :
    IsItoIntegral 𝓕 P T W H' J := by
  obtain ⟨⟨-, hL⟩, hJa, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨hH', ?_⟩, hJa, Hs, ?_, hconvJ⟩
  · refine lt_of_le_of_lt (le_of_eq ?_) hL
    refine lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [hae ω] with r hr
    rw [hr]
  · refine hconv.congr fun m => lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [hae ω] with r hr
    rw [hr]

lemma prog_gt {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (c : ℝ≥0) : IsStronglyProgressive 𝓕 (fun s ω => if c < s then u s ω else 0) := by
  intro s
  have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 s)]
      {p : Set.Iic s × Ω | c < (p.1 : ℝ≥0)} :=
    measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
  exact StronglyMeasurable.ite hm (hu s) stronglyMeasurable_const

lemma bmo_of_le {S : Setting Ω} {t T : ℝ≥0} {Z γ : ℝ≥0 → Ω → ℝ} {K c : ℝ}
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hγ : ∀ r : ℝ≥0, r ≤ T → ∀ ω, |γ r ω| ≤ c * |Z r ω|) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖γ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (c ^ 2 * K) * S.P A := by
  intro s hts hsT A hA
  have hpt : ∀ ω, ∫⁻ r in Icc (s : ℝ) T, ‖γ r.toNNReal ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    have hrT : r.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
    have h := hγ _ hrT ω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |γ r.toNNReal ω| ^ 2 ≤ (c * |Z r.toNNReal ω|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = c ^ 2 * |Z r.toNNReal ω| ^ 2 := by ring
  calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖γ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (c ^ 2) *
          ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := lintegral_mono hpt
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ ω in A,
          ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal K * S.P A) :=
        mul_le_mul' le_rfl (hZ s hts hsT A hA)
    _ = ENNReal.ofReal (c ^ 2 * K) * S.P A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c)]

lemma ae_ne (c : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ c := by
  rw [ae_iff]; simp

/-- **(4.17) without a stopping-time assumption.** If the agent starts at distance
`L̄^θ_t − x` below the upper barrier, then under `ℙ^{θ,Z}` the probability that he quits before `T`
is at most `Λ₀ (L̄^θ_t − x)`. The quitting time need not be a stopping time; a continuous version
`I` of `∫ I^h(θ; ·, Z) dB` is assumed. -/
theorem quit_prob_opt {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T)) :
    M.girsanov S t (M.alpha (fun _ _ => θ) Z) I {ω | M.hitTime θ t x η Z J ω < M.T}
      ≤ ENNReal.ofReal (M.Λ₀ * (M.Lbar θ t - x)) := by
  classical
  have := S.isProb
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJito, hJc⟩, hdr⟩ := id hA
  set α := M.alpha (fun _ _ => θ) Z with hαdef
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨τ, hτ, hτb, hτeq⟩ := quitting_time_optional_version M θ hM h31 S htT.le hA
  set δ := M.Lbar θ t - x with hδ
  have hαZ : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |α r ω| ≤ M.Λ₀ * |Z r ω| := fun r hr ω =>
    L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _
  have hZb' : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (max Kz 0) * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by gcongr; exact le_max_left _ _)
  -- the processes
  set β : ℝ≥0 → Ω → ℝ := fun s ω => if t < s then α s ω else 0 with hβdef
  set H : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then β s ω else 0 with hHdef
  set Zt : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then (if t < s then Z s ω else 0) else 0
    with hZtdef
  -- `β` has the Itô integral `I`
  have hsβ : startAt t β = fun s ω => if t < s then startAt t α s ω else 0 := by
    funext s ω
    by_cases h1 : t < s
    · simp [startAt, hβdef, h1, h1.le]
    · simp [startAt, hβdef, h1]
  have hIβ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I := by
    refine ito_congr hI (by rw [hsβ]; exact prog_gt hI.1.1 t) fun ω => ?_
    filter_upwards [ae_restrict_of_ae (ae_ne (t : ℝ)), ae_restrict_mem measurableSet_Icc]
      with r hr hrI
    have hne : r.toNNReal ≠ t := by
      intro h; apply hr; rw [← h, Real.coe_toNNReal _ hrI.1]
    rw [hsβ]
    by_cases h1 : t < r.toNNReal
    · simp only [h1, if_true]
    · have h2 : ¬ t ≤ r.toNNReal := fun h => h1 (lt_of_le_of_ne h (Ne.symm hne))
      simp [startAt, h1, h2]
  have hβα : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |β r ω| ≤ M.Λ₀ * |Z r ω| := by
    intro r hr ω
    simp only [hβdef]
    split_ifs
    · exact hαZ r hr ω
    · simp only [abs_zero]; exact mul_nonneg hΛ.le (abs_nonneg _)
  have hβbmo := bmo_of_le hZb' hβα
  -- stopped integrals
  obtain ⟨Ĩ, hĨ0, -⟩ := ito_stopped_continuous_version_optional S htT hI hIc hτ
    (fun ω => (hτb ω).1) (fun ω => (hτb ω).2)
  have hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ := by
    convert hĨ0 using 1
    funext s ω
    by_cases h1 : t < s <;> by_cases h2 : s ≤ τ ω
    · simp [startAt, hHdef, hβdef, h1, h2, h1.le]
    · simp [startAt, hHdef, hβdef, h1, h2]
    · simp [startAt, hHdef, hβdef, h1, h2]
    · simp [startAt, hHdef, hβdef, h1, h2]
  obtain ⟨Jt, hJt0, hJtv⟩ := ito_stopped_continuous_version_optional S htT hJito hJc hτ
    (fun ω => (hτb ω).1) (fun ω => (hτb ω).2)
  have hJt : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t Zt) Jt := by
    convert hJt0 using 1
    funext s ω
    by_cases h1 : t < s <;> by_cases h2 : s ≤ τ ω
    · simp [startAt, hZtdef, h1, h2, h1.le]
    · simp [startAt, hZtdef, h1, h2]
    · simp [startAt, hZtdef, h1, h2]
    · simp [startAt, hZtdef, h1, h2]
  -- BMO bounds for the stopped pair
  set Kb : ℝ := max (max M.Λ₀ 1) (max Kz 0) with hKb
  have hZt1 : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |Zt r ω| ≤ 1 * |Z r ω| := by
    intro r _ ω
    simp only [hZtdef, one_mul]
    split_ifs <;> simp
  have hZtbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Zt r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kb * S.P A := by
    intro s h1 h2 A hA'
    refine (bmo_of_le hZb' hZt1 s h1 h2 A hA').trans ?_
    gcongr
    rw [one_pow, one_mul]
    exact le_max_right _ _
  have hHZt : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |H r ω| ≤ Kb * |Zt r ω| := by
    intro r _ hr ω
    have hK : M.Λ₀ ≤ Kb := (le_max_left _ _).trans (le_max_left _ _)
    simp only [hHdef, hβdef, hZtdef]
    split_ifs
    · exact (hαZ r hr ω).trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
    · simp
    · simp
  obtain ⟨hQprob, hNint, hN0⟩ :=
    girsanov_bmo_mean_zero S t M.T htT.le Zt H Jt Ĩ Kb hZtbmo hHZt hJt hĨ
  -- the event `{τ < T}` is `𝓕_{τ+}`-measurable
  have hUs : ∀ s, MeasurableSet[S.filt t s] ({ω | τ ω < M.T} ∩ {ω | τ ω < s}) := by
    intro s
    have : {ω | τ ω < M.T} ∩ {ω | τ ω < s} = {ω | τ ω < min M.T s} := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, lt_min_iff]
    rw [this]
    exact (S.filt t).mono (min_le_right _ _) _ (hτ _)
  have hUm : MeasurableSet {ω | τ ω < M.T} := (S.filt t).le _ _ (hτ M.T)
  have hf : ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ s, MeasurableSet[S.filt t s]
      (({ω | τ ω < M.T}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' B ∩ {ω | τ ω < s}) := by
    intro B _ s
    rcases indicator_const_preimage {ω | τ ω < M.T} B (1 : ℝ≥0∞) with h | h | h | h
    · rw [show (({ω | τ ω < M.T}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' B) = univ from h, univ_inter]
      exact hτ s
    · rw [show (({ω | τ ω < M.T}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' B) = {ω | τ ω < M.T} from h]
      exact hUs s
    · rw [show (({ω | τ ω < M.T}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' B) = {ω | τ ω < M.T}ᶜ from h]
      have : {ω | τ ω < M.T}ᶜ ∩ {ω | τ ω < s} =
          {ω | τ ω < s} \ ({ω | τ ω < M.T} ∩ {ω | τ ω < s}) := by
        ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_diff]; tauto
      rw [this]; exact (hτ s).diff (hUs s)
    · rw [show (({ω | τ ω < M.T}.indicator (1 : Ω → ℝ≥0∞)) ⁻¹' B) = ∅ from h, empty_inter]
      exact @MeasurableSet.empty _ (S.filt t s)
  have htrans := girsanov_stopped_contract_bmo M S htT hβbmo hIβ hIc hτ hτb
    (fun s _ ω => rfl) hĨ hf
  rw [lintegral_indicator_one hUm, lintegral_indicator_one hUm] at htrans
  -- `ℙ^β = ℙ^α`
  have hβα_meas : M.girsanov S t β I = M.girsanov S t α I := by
    unfold Model.girsanov
    congr 1
    funext ω
    congr 3
    refine congrArg _ (setIntegral_congr_ae measurableSet_Icc ?_)
    filter_upwards [ae_ne (t : ℝ)] with r hr hrI
    have hlt : t < r.toNNReal :=
      Real.lt_toNNReal_iff_coe_lt.2 (lt_of_le_of_ne hrI.1 (Ne.symm hr))
    simp only [hβdef, hlt, if_true]
  -- `hitTime` and `τ` agree `ℙ^α`-a.s.
  have hac : M.girsanov S t α I ≪ S.P := withDensity_absolutelyContinuous _ _
  have hset : {ω | M.hitTime θ t x η Z J ω < M.T} =ᵐ[M.girsanov S t α I]
      {ω | τ ω < M.T} := by
    refine hac.ae_le (hτeq.mono fun ω h => ?_)
    show (M.hitTime θ t x η Z J ω < M.T) = (τ ω < M.T)
    rw [h]
  rw [measure_congr hset, ← hβα_meas, ← htrans]
  -- the bound under `ℙ^H`
  set Q := M.girsanov S t H Ĩ with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure Q := hQprob
  set N : Ω → ℝ := fun ω => Jt M.T ω - Jt t ω -
    ∫ r in Icc (t : ℝ) M.T, Zt r.toNNReal ω * H r.toNNReal ω with hNdef
  have hpath := eq_4_17_path_bound M θ hM h31 S t htT.le x η Z J hA
  have hptP : ∀ᵐ ω ∂S.P, {ω | τ ω < M.T}.indicator (fun _ => 1 / M.Λ₀) ω ≤ δ - N ω := by
    filter_upwards [hpath, hτeq, hJtv] with ω hp he hv
    have hτT : (τ ω : ℝ) ≤ M.T := by exact_mod_cast (hτb ω).2
    have hvT : Jt M.T ω = J (τ ω) ω - J t ω := by
      rw [hv M.T, max_eq_left htT.le, min_self, min_eq_left (hτb ω).2]
    have hvt : Jt t ω = 0 := by
      rw [hv t, max_self, min_eq_left htT.le, min_eq_right (hτb ω).1, sub_self]
    have hint : ∫ r in Icc (t : ℝ) M.T, Zt r.toNNReal ω * H r.toNNReal ω =
        ∫ r in Icc (t : ℝ) (τ ω), α r.toNNReal ω * Z r.toNNReal ω := by
      have hpt : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Icc (t : ℝ) M.T →
          Zt r.toNNReal ω * H r.toNNReal ω =
            (Icc (t : ℝ) (τ ω)).indicator (fun r => α r.toNNReal ω * Z r.toNNReal ω) r := by
        filter_upwards [ae_ne (t : ℝ)] with r hr hrI
        have hlt : t < r.toNNReal :=
          Real.lt_toNNReal_iff_coe_lt.2 (lt_of_le_of_ne hrI.1 (Ne.symm hr))
        by_cases hτr : r.toNNReal ≤ τ ω
        · have hmem : r ∈ Icc (t : ℝ) (τ ω) := ⟨hrI.1, (Real.toNNReal_le_iff_le_coe).1 hτr⟩
          rw [indicator_of_mem hmem]
          simp only [hZtdef, hHdef, hβdef, hτr, hlt, if_true]
          ring
        · have hmem : r ∉ Icc (t : ℝ) (τ ω) :=
            fun h => hτr ((Real.toNNReal_le_iff_le_coe).2 h.2)
          rw [indicator_of_notMem hmem]
          simp only [hZtdef, hHdef, hτr, if_false, mul_zero]
      rw [setIntegral_congr_ae measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
        Icc_inter_Icc, max_self, min_eq_right hτT]
    have hNω : N ω = J (τ ω) ω - J t ω -
        ∫ r in Icc (t : ℝ) (τ ω), α r.toNNReal ω * Z r.toNNReal ω := by
      simp only [hNdef]; rw [hvT, hvt, hint]; ring
    rw [hNω, indicator_apply]
    rw [← he] at hp
    simp only [mem_setOf_eq]
    split_ifs with hc
    · simp only [hc, if_true] at hp; linarith
    · simp only [hc, if_false] at hp; linarith
  have hptQ := hQP.ae_le hptP
  have hint1 : Integrable ({ω | τ ω < M.T}.indicator (fun _ => 1 / M.Λ₀)) Q :=
    (integrable_const _).indicator hUm
  have hNint' : Integrable N Q := hNint
  have hN0' : ∫ ω, N ω ∂Q = 0 := hN0
  have hint2 : Integrable (fun ω => δ - N ω) Q := (integrable_const δ).sub hNint'
  have hmono := integral_mono_ae hint1 hint2 hptQ
  rw [integral_indicator_const _ hUm, integral_sub (integrable_const δ) hNint', hN0',
    integral_const, probReal_univ, one_smul, sub_zero, smul_eq_mul] at hmono
  have hreal : Q.real {ω | τ ω < M.T} ≤ M.Λ₀ * δ := by
    have := mul_le_mul_of_nonneg_left hmono hΛ.le
    rwa [← mul_assoc, mul_comm M.Λ₀ (Q.real _), mul_assoc, mul_one_div_cancel hΛ.ne',
      mul_one] at this
  rw [← ofReal_measureReal (measure_ne_top Q _)]
  exact ENNReal.ofReal_le_ofReal hreal

end Q417o
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace OptN

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Dyadic approximation from above, capped at `u`. -/
noncomputable def dy (n : ℕ) (u σ : ℝ≥0) : ℝ≥0 := min u ((⌈(2:ℝ≥0) ^ n * σ⌉₊ : ℝ≥0) / 2 ^ n)

lemma dy_ge {n : ℕ} {u σ : ℝ≥0} (h : σ ≤ u) : σ ≤ dy n u σ := by
  refine le_min h ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma dy_le {n : ℕ} {u σ : ℝ≥0} : dy n u σ ≤ u := min_le_left _ _

lemma dy_le_add {n : ℕ} {u σ : ℝ≥0} : dy n u σ ≤ σ + (1/2) ^ n := by
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num),
    one_pow, mul_comm σ]
  exact (Nat.ceil_lt_add_one (zero_le (a := (2:ℝ≥0) ^ n * σ))).le

lemma dy_tendsto {u σ : ℝ≥0} (h : σ ≤ u) : Tendsto (fun n => dy n u σ) atTop (𝓝 σ) := by
  have h2 : Tendsto (fun n : ℕ => σ + (1/2 : ℝ≥0) ^ n) atTop (𝓝 σ) := by
    simpa using tendsto_const_nhds.add
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/2) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => dy_ge h) (fun n => dy_le_add)

lemma min_meas_o {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) (i : ℝ≥0) :
    Measurable[𝓕 i] (fun ω => min (τ ω) i) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  apply measurable_of_Iio
  intro a
  by_cases hia : i < a
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = univ := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact lt_of_le_of_lt (min_le_right _ _) hia
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => min (τ ω) i) ⁻¹' Iio a = {ω | τ ω < a} := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hia
      · exact Or.inl
    rw [this]; exact 𝓕.mono (not_lt.1 hia) _ (hτ a)

/-- A version of `J_σ − J_t − ∫_t^σ g`. -/
noncomputable def stopV (T t : ℝ≥0) (J g : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun k => J (dy k T (σ ω)) ω) - J t ω - ∫ r in Icc (t : ℝ) (σ ω), g r.toNNReal ω

lemma stopV_eq {T t : ℝ≥0} {J g : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {ω : Ω}
    (hσt : t ≤ σ ω) (hσT : σ ω ≤ T) (hc : ContinuousOn (fun s => J s ω) (Icc t T)) :
    stopV T t J g σ ω = J (σ ω) ω - J t ω - ∫ r in Icc (t : ℝ) (σ ω), g r.toNNReal ω := by
  unfold stopV
  have hd : Tendsto (fun k => dy k T (σ ω)) atTop (𝓝[Icc t T] (σ ω)) :=
    tendsto_nhdsWithin_iff.2 ⟨dy_tendsto hσT, Eventually.of_forall fun n =>
      ⟨hσt.trans (dy_ge hσT), dy_le⟩⟩
  have hl := ((hc _ ⟨hσt, hσT⟩).tendsto.comp hd).limUnder_eq
  simp only [Function.comp_def] at hl
  rw [hl]

lemma min_toNNReal' {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

/-- The version `stopV` stopped at `σ` is progressive: `1_{σ < s} V` is progressive. -/
lemma stopV_prog (S : Setting Ω) {t T : ℝ≥0} {J g : ℝ≥0 → Ω → ℝ}
    (hJa : StronglyAdapted (S.filt t) J) (hg : IsStronglyProgressive (S.filt t) g)
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσt : ∀ ω, t ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T) (i : ℝ≥0) :
    StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if σ q.2 < (q.1 : ℝ≥0) then stopV T t J g σ q.2 else 0) := by
  by_cases hti : i < t
  · have h0 : (fun q : Iic i × Ω => if σ q.2 < (q.1 : ℝ≥0) then stopV T t J g σ q.2 else 0) =
        fun _ => 0 := by
      funext q
      rw [if_neg]
      exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (hti.le.trans (hσt q.2)))
    rw [h0]; exact stronglyMeasurable_const
  have hti' : t ≤ i := not_lt.1 hti
  set G : ℕ → ℕ → Iic i × Ω → ℝ := fun k j q =>
    if min T ((j : ℝ≥0) / 2 ^ k) < (q.1 : ℝ≥0) then J (min T ((j : ℝ≥0) / 2 ^ k)) q.2
    else J t q.2 with hG
  have hJt : StronglyMeasurable[S.filt t i] (J t) := (hJa t).mono ((S.filt t).mono hti')
  have hm0 := min_meas_o hσ i
  have hGm : ∀ k j, Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)] (G k j) := by
    intro k j
    by_cases hv : min T ((j : ℝ≥0) / 2 ^ k) < i
    · have hJv : StronglyMeasurable[S.filt t i] (J (min T ((j : ℝ≥0) / 2 ^ k))) :=
        (hJa _).mono ((S.filt t).mono hv.le)
      let _ : MeasurableSpace Ω := S.filt t i
      have h1 : Measurable (J (min T ((j : ℝ≥0) / 2 ^ k))) := hJv.measurable
      have h2 : Measurable (J t) := hJt.measurable
      exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp measurable_fst)) (h1.comp measurable_snd)
        (h2.comp measurable_snd)
    · have : G k j = fun q => J t q.2 := by
        funext q
        simp only [hG]
        rw [if_neg]
        exact not_lt.2 ((q.1.2 : (q.1 : ℝ≥0) ≤ i).trans (not_lt.1 hv))
      rw [this]
      let _ : MeasurableSpace Ω := S.filt t i
      have h2 : Measurable (J t) := hJt.measurable
      exact h2.comp measurable_snd
  -- joint measurability of `g` read on `[0, i]`
  have he : Measurable[borel ℝ |>.prod (S.filt t i), Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal i, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic i),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hgj : Measurable[borel ℝ |>.prod (S.filt t i)]
      (fun p : ℝ × Ω => g (min p.1.toNNReal i) p.2) := ((hg i).comp_measurable he).measurable
  clear_value G
  let _ : MeasurableSpace Ω := S.filt t i
  have hm : Measurable (fun ω => min (σ ω) i) := hm0
  have hJt' : Measurable (J t) := hJt.measurable
  have hsel : ∀ k, Measurable (fun q : Iic i × Ω =>
      G k (⌈(2:ℝ≥0) ^ k * min (σ q.2) i⌉₊) q) := by
    intro k
    have hF : Measurable (fun p : (Iic i × Ω) × ℕ => G k p.2 p.1) :=
      measurable_from_prod_countable_left (fun j => hGm k j)
    have hj : Measurable (fun q : Iic i × Ω => ⌈(2:ℝ≥0) ^ k * min (σ q.2) i⌉₊) :=
      ((hm.comp measurable_snd).const_mul _).nat_ceil
    exact hF.comp (measurable_id.prodMk hj)
  have hlim : StronglyMeasurable (fun q : Iic i × Ω => limUnder atTop
      (fun k => G k (⌈(2:ℝ≥0) ^ k * min (σ q.2) i⌉₊) q)) :=
    StronglyMeasurable.limUnder fun k => (hsel k).stronglyMeasurable
  set m : Iic i × Ω → ℝ := fun q => ((min (min (σ q.2) i) (q.1 : ℝ≥0) : ℝ≥0) : ℝ) with hm_def
  have hmm : Measurable m :=
    NNReal.continuous_coe.measurable.comp ((hm.comp measurable_snd).min
      (measurable_subtype_coe.comp measurable_fst))
  clear_value m
  have hF : StronglyMeasurable (fun p : (Iic i × Ω) × ℝ =>
      if (t : ℝ) ≤ p.2 ∧ p.2 ≤ m p.1 then g (min p.2.toNNReal i) p.1.2 else 0) := by
    refine Measurable.stronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hmm.comp measurable_fst))
    · exact hgj.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hD := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  have hset : MeasurableSet {q : Iic i × Ω | min (σ q.2) i < (q.1 : ℝ≥0)} :=
    measurableSet_lt (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst)
  have key : StronglyMeasurable (fun q : Iic i × Ω => if min (σ q.2) i < (q.1 : ℝ≥0) then
      limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (σ q.2) i⌉₊) q) - J t q.2 -
        (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then g (min r.toNNReal i) q.2 else 0))
      else 0) :=
    StronglyMeasurable.ite hset ((hlim.sub (hJt'.comp measurable_snd).stronglyMeasurable).sub hD)
      stronglyMeasurable_const
  have heq : (fun q : Iic i × Ω => if min (σ q.2) i < (q.1 : ℝ≥0) then
      limUnder atTop (fun k => G k (⌈(2:ℝ≥0) ^ k * min (σ q.2) i⌉₊) q) - J t q.2 -
        (∫ r, (if (t : ℝ) ≤ r ∧ r ≤ m q then g (min r.toNNReal i) q.2 else 0))
      else 0) =
      (fun q : Iic i × Ω => if σ q.2 < (q.1 : ℝ≥0) then stopV T t J g σ q.2 else 0) := by
    funext q
    have hqi : (q.1 : ℝ≥0) ≤ i := q.1.2
    by_cases h : σ q.2 < (q.1 : ℝ≥0)
    · have hmin : min (σ q.2) i = σ q.2 := min_eq_left (h.le.trans hqi)
      have hmq : m q = (σ q.2 : ℝ) := by
        simp only [hm_def, hmin, min_eq_left h.le]
      rw [if_pos (by rwa [hmin]), if_pos h]
      unfold stopV
      congr 1
      · rw [hmin]
        have hd := dy_tendsto (hσT q.2)
        have hev : (fun k => G k (⌈(2:ℝ≥0) ^ k * σ q.2⌉₊) q) =ᶠ[atTop]
            (fun k => J (dy k T (σ q.2)) q.2) := by
          filter_upwards [hd.eventually (gt_mem_nhds h)] with k hk
          simp only [hG]
          unfold dy at hk
          rw [if_pos hk]
          rfl
        unfold limUnder
        rw [Filter.map_congr hev]
      · have : (fun r : ℝ => if (t : ℝ) ≤ r ∧ r ≤ m q then g (min r.toNNReal i) q.2 else 0) =
            (Icc (t : ℝ) (σ q.2)).indicator (fun r => g r.toNNReal q.2) := by
          funext r
          simp only [indicator, mem_Icc, hmq]
          split_ifs with hr
          · have hri : r ≤ (i : ℝ) := hr.2.trans (by exact_mod_cast (h.le.trans hqi))
            rw [min_toNNReal' hri]
          · rfl
        rw [this, integral_indicator measurableSet_Icc]
    · have hn : ¬ min (σ q.2) i < (q.1 : ℝ≥0) := by
        intro h'
        rcases min_lt_iff.1 h' with h1 | h1
        · exact h h1
        · exact absurd hqi (not_le.2 h1)
      rw [if_neg hn, if_neg h]
  rw [heq] at key
  exact key

/-- `stopV` is `𝓕_{σ+}`-measurable. -/
lemma stopV_plus (S : Setting Ω) {t T : ℝ≥0} {J g : ℝ≥0 → Ω → ℝ}
    (hJa : StronglyAdapted (S.filt t) J) (hg : IsStronglyProgressive (S.filt t) g)
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσt : ∀ ω, t ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T) {B : Set ℝ} (hB : MeasurableSet B) (s : ℝ≥0) :
    MeasurableSet[S.filt t s] (stopV T t J g σ ⁻¹' B ∩ {ω | σ ω < s}) := by
  have h := stopV_prog S hJa hg hσ hσt hσT s
  have hsl : Measurable[S.filt t s, Subtype.instMeasurableSpace.prod (S.filt t s)]
      (fun ω : Ω => ((⟨s, Set.mem_Iic.2 le_rfl⟩ : Set.Iic s), ω)) :=
    measurable_const.prodMk measurable_id
  have hφ : Measurable[S.filt t s] (fun ω => if σ ω < s then stopV T t J g σ ω else 0) :=
    (h.comp_measurable hsl).measurable
  have : stopV T t J g σ ⁻¹' B ∩ {ω | σ ω < s} =
      (fun ω => if σ ω < s then stopV T t J g σ ω else 0) ⁻¹' B ∩ {ω | σ ω < s} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [if_pos h2], h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [if_pos h2] at h1, h2⟩
  rw [this]
  exact (hφ hB).inter (hσ s)


lemma meas_of_plus {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {V : Ω → ℝ}
    (hV : ∀ B : Set ℝ, MeasurableSet B → ∀ s, MeasurableSet[𝓕 s] (V ⁻¹' B ∩ {ω | σ ω < s})) :
    Measurable V := by
  intro B hB
  have : V ⁻¹' B = ⋃ n : ℕ, V ⁻¹' B ∩ {ω | σ ω < n} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_gt (σ ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hV B hB n)

/-- **Optional stopping under the Girsanov measure.** Let `Z` satisfy the BMO bound with constant
`K`, `|α| ≤ K |Z|` on `[0, T]`, and let `J = ∫ Z 1_{[t,T]} dB`, `I = ∫ α 1_{[t,T]} dB` have a.s.
continuous paths on `[t, T]`. For every `𝔽^t`-optional time `σ ∈ [t, T]`, the stopped
`ℙ^α`-martingale `N_σ = J_σ − J_t − ∫_t^σ Z α dr` is `ℙ^α`-integrable with mean zero. -/
theorem opt_mean_zero {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω)
    {t : ℝ≥0} (htT : t < M.T) {Z α J I : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t M.T))
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t α) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T) :
    Integrable (fun ω => J (σ ω) ω - J t ω -
        ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω) (M.girsanov S t α I) ∧
      ∫ ω, (J (σ ω) ω - J t ω - ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω)
        ∂(M.girsanov S t α I) = 0 := by
  classical
  have := S.isProb
  -- the processes
  set β : ℝ≥0 → Ω → ℝ := fun s ω => if t < s then α s ω else 0 with hβdef
  set H : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ σ ω then β s ω else 0 with hHdef
  set Zt : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ σ ω then (if t < s then Z s ω else 0) else 0
    with hZtdef
  have hsβ : startAt t β = fun s ω => if t < s then startAt t α s ω else 0 := by
    funext s ω
    by_cases h1 : t < s
    · simp [startAt, hβdef, h1, h1.le]
    · simp [startAt, hβdef, h1]
  have hIβ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) I := by
    refine Q417o.ito_congr hI (by rw [hsβ]; exact Q417o.prog_gt hI.1.1 t) fun ω => ?_
    filter_upwards [ae_restrict_of_ae (Q417o.ae_ne (t : ℝ)), ae_restrict_mem measurableSet_Icc]
      with r hr hrI
    have hne : r.toNNReal ≠ t := by
      intro h; apply hr; rw [← h, Real.coe_toNNReal _ hrI.1]
    rw [hsβ]
    by_cases h1 : t < r.toNNReal
    · simp only [h1, if_true]
    · have h2 : ¬ t ≤ r.toNNReal := fun h => h1 (lt_of_le_of_ne h (Ne.symm hne))
      simp [startAt, h1, h2]
  have hβα : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |β r ω| ≤ K * |Z r ω| := by
    intro r hr ω
    simp only [hβdef]
    split_ifs
    · exact hαZ r hr ω
    · simp only [abs_zero]
      exact (abs_nonneg _).trans (hαZ r hr ω)
  have hβbmo := Q417o.bmo_of_le hZ hβα
  obtain ⟨Ĩ, hĨ0, -⟩ := ito_stopped_continuous_version_optional S htT hI hIc hσ
    (fun ω => (hσb ω).1) (fun ω => (hσb ω).2)
  have hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t H) Ĩ := by
    convert hĨ0 using 1
    funext s ω
    by_cases h1 : t < s <;> by_cases h2 : s ≤ σ ω
    · simp [startAt, hHdef, hβdef, h1, h2, h1.le]
    · simp [startAt, hHdef, hβdef, h1, h2]
    · simp [startAt, hHdef, hβdef, h1, h2]
    · simp [startAt, hHdef, hβdef, h1, h2]
  obtain ⟨Jt, hJt0, hJtv⟩ := ito_stopped_continuous_version_optional S htT hJ hJc hσ
    (fun ω => (hσb ω).1) (fun ω => (hσb ω).2)
  have hJt : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t Zt) Jt := by
    convert hJt0 using 1
    funext s ω
    by_cases h1 : t < s <;> by_cases h2 : s ≤ σ ω
    · simp [startAt, hZtdef, h1, h2, h1.le]
    · simp [startAt, hZtdef, h1, h2]
    · simp [startAt, hZtdef, h1, h2]
    · simp [startAt, hZtdef, h1, h2]
  set Kb : ℝ := max K 1 with hKb
  have hZt1 : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |Zt r ω| ≤ 1 * |Z r ω| := by
    intro r _ ω
    simp only [hZtdef, one_mul]
    split_ifs <;> simp
  have hZtbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Zt r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kb * S.P A := by
    intro s h1 h2 A hA'
    refine (Q417o.bmo_of_le hZ hZt1 s h1 h2 A hA').trans ?_
    gcongr
    rw [one_pow, one_mul]
    exact le_max_left _ _
  have hHZt : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |H r ω| ≤ Kb * |Zt r ω| := by
    intro r _ hr ω
    simp only [hHdef, hβdef, hZtdef]
    split_ifs
    · exact (hαZ r hr ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · simp
    · simp
  obtain ⟨hQprob, hNint, hN0⟩ :=
    girsanov_bmo_mean_zero S t M.T htT.le Zt H Jt Ĩ Kb hZtbmo hHZt hJt hĨ
  set Q := M.girsanov S t H Ĩ with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hPP : M.girsanov S t α I ≪ S.P := withDensity_absolutelyContinuous _ _
  -- `ℙ^β = ℙ^α`
  have hβα_meas : M.girsanov S t β I = M.girsanov S t α I := by
    unfold Model.girsanov
    congr 1
    funext ω
    congr 3
    refine congrArg _ (setIntegral_congr_ae measurableSet_Icc ?_)
    filter_upwards [Q417o.ae_ne (t : ℝ)] with r hr hrI
    have hlt : t < r.toNNReal :=
      Real.lt_toNNReal_iff_coe_lt.2 (lt_of_le_of_ne hrI.1 (Ne.symm hr))
    simp only [hβdef, hlt, if_true]
  -- the `𝓕_{σ+}`-measurable version
  set g : ℝ≥0 → Ω → ℝ := fun r ω => startAt t Z r ω * startAt t α r ω with hgdef
  have hg : IsStronglyProgressive (S.filt t) g := fun i => (hJ.1.1 i).mul (hI.1.1 i)
  set V : Ω → ℝ := stopV M.T t J g σ with hVdef
  set Nσ : Ω → ℝ := fun ω => J (σ ω) ω - J t ω -
    ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω with hNσ
  have hVN : V =ᵐ[S.P] Nσ := by
    filter_upwards [hJc] with ω hc
    simp only [hVdef, hNσ]
    rw [stopV_eq (hσb ω).1 (hσb ω).2 hc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have htr : t ≤ r.toNNReal :=
      (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg t).trans hr.1)).2 hr.1
    simp only [hgdef, startAt, htr, if_true]
  have hVplus : ∀ B : Set ℝ, MeasurableSet B → ∀ s, MeasurableSet[S.filt t s]
      (V ⁻¹' B ∩ {ω | σ ω < s}) := fun B hB s =>
    stopV_plus S hJ.2.1 hg hσ (fun ω => (hσb ω).1) (fun ω => (hσb ω).2) hB s
  have hVm : Measurable V := meas_of_plus hVplus
  -- `Ñ = N_σ`
  set N : Ω → ℝ := fun ω => Jt M.T ω - Jt t ω -
    ∫ r in Icc (t : ℝ) M.T, Zt r.toNNReal ω * H r.toNNReal ω with hNdef
  have hNN : N =ᵐ[S.P] Nσ := by
    filter_upwards [hJtv] with ω hv
    have hσT : (σ ω : ℝ) ≤ M.T := by exact_mod_cast (hσb ω).2
    have hvT : Jt M.T ω = J (σ ω) ω - J t ω := by
      rw [hv M.T, max_eq_left htT.le, min_self, min_eq_left (hσb ω).2]
    have hvt : Jt t ω = 0 := by
      rw [hv t, max_self, min_eq_left htT.le, min_eq_right (hσb ω).1, sub_self]
    have hint : ∫ r in Icc (t : ℝ) M.T, Zt r.toNNReal ω * H r.toNNReal ω =
        ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω := by
      have hpt : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Icc (t : ℝ) M.T →
          Zt r.toNNReal ω * H r.toNNReal ω =
            (Icc (t : ℝ) (σ ω)).indicator (fun r => Z r.toNNReal ω * α r.toNNReal ω) r := by
        filter_upwards [Q417o.ae_ne (t : ℝ)] with r hr hrI
        have hlt : t < r.toNNReal :=
          Real.lt_toNNReal_iff_coe_lt.2 (lt_of_le_of_ne hrI.1 (Ne.symm hr))
        by_cases hσr : r.toNNReal ≤ σ ω
        · have hmem : r ∈ Icc (t : ℝ) (σ ω) := ⟨hrI.1, (Real.toNNReal_le_iff_le_coe).1 hσr⟩
          rw [indicator_of_mem hmem]
          simp only [hZtdef, hHdef, hβdef, hσr, hlt, if_true]
        · have hmem : r ∉ Icc (t : ℝ) (σ ω) :=
            fun h => hσr ((Real.toNNReal_le_iff_le_coe).2 h.2)
          rw [indicator_of_notMem hmem]
          simp only [hZtdef, hHdef, hσr, if_false, mul_zero]
      rw [setIntegral_congr_ae measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
        Icc_inter_Icc, max_self, min_eq_right hσT]
    simp only [hNdef, hNσ]
    rw [hvT, hvt, hint]; ring
  have hVN' : V =ᵐ[Q] N := hQP.ae_le (hVN.trans hNN.symm)
  -- transfer of the positive and negative parts
  have htr : ∀ (φ : ℝ → ℝ), Measurable φ →
      ∫⁻ ω, ENNReal.ofReal (φ (V ω)) ∂Q = ∫⁻ ω, ENNReal.ofReal (φ (V ω)) ∂(M.girsanov S t α I) := by
    intro φ hφ
    rw [← hβα_meas]
    refine girsanov_stopped_contract_bmo M S htT hβbmo hIβ hIc hσ hσb (fun s _ ω => rfl) hĨ ?_
    intro B hB s
    have : (fun ω => ENNReal.ofReal (φ (V ω))) ⁻¹' B =
        V ⁻¹' ((fun y => ENNReal.ofReal (φ y)) ⁻¹' B) := rfl
    rw [this]
    exact hVplus _ ((ENNReal.measurable_ofReal.comp hφ) hB) s
  have hVQint : Integrable V Q := hNint.congr hVN'.symm
  have hpos := htr id measurable_id
  have hneg := htr (fun y => -y) measurable_neg
  simp only [id] at hpos hneg
  have hVPint : Integrable V (M.girsanov S t α I) := by
    refine ⟨hVm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h1 : ∫⁻ ω, ENNReal.ofReal (V ω) ∂Q < ⊤ := by
      have := hVQint.2
      refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) this
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have h2 : ∫⁻ ω, ENNReal.ofReal (-V ω) ∂Q < ⊤ := by
      have := hVQint.2
      refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) this
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    rw [hpos] at h1; rw [hneg] at h2
    calc ∫⁻ ω, ‖V ω‖ₑ ∂(M.girsanov S t α I)
        ≤ ∫⁻ ω, (ENNReal.ofReal (V ω) + ENNReal.ofReal (-V ω)) ∂(M.girsanov S t α I) := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs]
          rcases le_total 0 (V ω) with h | h
          · rw [abs_of_nonneg h]; exact le_self_add
          · rw [abs_of_nonpos h]; exact le_add_self
      _ = ∫⁻ ω, ENNReal.ofReal (V ω) ∂(M.girsanov S t α I) +
            ∫⁻ ω, ENNReal.ofReal (-V ω) ∂(M.girsanov S t α I) :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp hVm) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1, h2⟩
  have hVNP : V =ᵐ[M.girsanov S t α I] Nσ := hPP.ae_le hVN
  refine ⟨hVPint.congr hVNP, ?_⟩
  rw [← integral_congr_ae hVNP,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hVPint, ← hpos, ← hneg,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hVQint, integral_congr_ae hVN']
  exact hN0

end OptN
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (S : Setting Ω)
    {t : ℝ≥0} (htT : t < M.T) {Z α J I : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t M.T))
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t α) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T) :
    Integrable (fun ω => J (σ ω) ω - J t ω -
        ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω) (M.girsanov S t α I) ∧
      ∫ ω, (J (σ ω) ω - J t ω - ∫ r in Icc (t : ℝ) (σ ω), Z r.toNNReal ω * α r.toNNReal ω)
        ∂(M.girsanov S t α I) = 0 :=
  DynPrincipalAgent.HJB.OptN.opt_mean_zero M S htT hZ hαZ hJ hJc hI hIc hσ hσb
