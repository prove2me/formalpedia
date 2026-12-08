-- Prove2me | solution 1 for DynPrincipalAgent.HJB.eq_2_20_a_priori_from
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:24:18.818942+00:00
-- url     : https://prove2.me/submissions/8f5afde8-cd69-4cb1-99e3-55bba16c6fd0

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_cb.hex_72.Thm_DynPrincipalAgent_HJB_eq_2_20_path_bound_from
import Theorems.hex_de.hex_3a.Thm_DynPrincipalAgent_HJB_girsanov_optional_stopping_mean_zero
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero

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
namespace R220

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma meas_of_plus {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {A : Set Ω}
    (hA : ∀ s, MeasurableSet[𝓕 s] (A ∩ {ω | σ ω < s})) : MeasurableSet A := by
  have : A = ⋃ n : ℕ, A ∩ {ω | σ ω < n} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_gt (σ ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hA n)

lemma mem_aux {u T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (u : ℝ) T) :
    u ≤ r.toNNReal ∧ r.toNNReal ≤ T ∧ r ∈ Icc (0:ℝ) T := by
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg u).trans hr.1
  exact ⟨(Real.le_toNNReal_iff_coe_le hr0).2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2, hr0, hr.2⟩

/-- **(2.20) from a random time.** Let `σ ∈ [t, T]` be optional, `A ∈ 𝓕_{σ+}`, and suppose that
a.s. on `A`, `L̄^θ_σ − 𝒳_σ ≤ δ`. Then
`𝔼^{θ,Z}[1_A ∫_σ^T (|Z|² + C₀ − η) dr] ≤ (2Λ₀³ + Λ₀) δ ℙ^{θ,Z}(A)`. -/
theorem a_priori_from {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T)
    {A : Set Ω} (hAσ : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω < s}))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂S.P, ω ∈ A → M.Lbar θ (σ ω) - M.fwd θ t x η Z J (σ ω) ω ≤ δ) :
    ∫⁻ ω in A, ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ∂volume
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
      ≤ ENNReal.ofReal ((2 * M.Λ₀ ^ 3 + M.Λ₀) * δ) *
        M.girsanov S t (M.alpha (fun _ _ => θ) Z) I A := by
  classical
  have := S.isProb
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJito, hJc⟩, hdr⟩ := id hA
  set α := M.alpha (fun _ _ => θ) Z with hαdef
  have hΛ := L34.Λ₀_pos M hM
  set C : ℝ := 2 * M.Λ₀ ^ 3 + M.Λ₀ with hCdef
  have hC : 0 < C := by positivity
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ B : Set Ω, MeasurableSet[S.filt t s] B →
      ∫⁻ ω in B, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P B := fun s h1 h2 B hB =>
    (hZb s h1 h2 B hB).trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, r ≤ M.T → ∀ ω, |α r ω| ≤ K * |Z r ω| := fun r hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t α I) :=
    (girsanov_bmo_mean_zero S t M.T htT.le Z α J I K hZK (fun r _ hr ω => hαZ r hr ω)
      hJito hI).1
  set Q := M.girsanov S t α I with hQ
  have hac : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  -- the switched time `ρ = T` on `A`, `σ` off `A`
  set ρ : Ω → ℝ≥0 := fun ω => if ω ∈ A then M.T else σ ω with hρdef
  have hρ : ∀ s, MeasurableSet[S.filt t s] {ω | ρ ω < s} := by
    intro s
    have : {ω | ρ ω < s} = ((A ∩ {ω | σ ω < s}) ∩ {_ω | M.T < s}) ∪
        ({ω | σ ω < s} \ (A ∩ {ω | σ ω < s})) := by
      ext ω
      simp only [hρdef, mem_setOf_eq, mem_union, mem_inter_iff, mem_diff]
      by_cases hω : ω ∈ A
      · simp only [hω, if_true, true_and, not_true_eq_false, false_and, or_false, and_false]
        constructor
        · intro h; exact Or.inl ⟨lt_of_le_of_lt (hσb ω).2 h, h⟩
        · rintro (h | h)
          · exact h.2
          · exact absurd h.1 h.2
      · simp only [hω, if_false, false_and, false_or, not_false_eq_true, and_true,
          true_and]
    rw [this]
    exact ((hAσ s).inter (MeasurableSet.const _)).union ((hσ s).diff (hAσ s))
  have hρb : ∀ ω, t ≤ ρ ω ∧ ρ ω ≤ M.T := by
    intro ω
    simp only [hρdef]
    split_ifs
    · exact ⟨htT.le, le_rfl⟩
    · exact hσb ω
  obtain ⟨hintσ, hzeroσ⟩ := girsanov_optional_stopping_mean_zero M S htT hZK hαZ hJito hJc hI hIc
    hσ hσb
  obtain ⟨hintρ, hzeroρ⟩ := girsanov_optional_stopping_mean_zero M S htT hZK hαZ hJito hJc hI hIc
    hρ hρb
  set N : ℝ≥0 → Ω → ℝ := fun u ω => J u ω - J t ω -
    ∫ r in Icc (t : ℝ) u, α r.toNNReal ω * Z r.toNNReal ω with hNdef
  have hNcomm : ∀ u ω, J u ω - J t ω - ∫ r in Icc (t : ℝ) u, Z r.toNNReal ω * α r.toNNReal ω =
      N u ω := by
    intro u ω
    simp only [hNdef]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)
  have hAm : MeasurableSet A := meas_of_plus hAσ
  have hintρ' : Integrable (fun ω => N (ρ ω) ω) Q := by
    refine hintρ.congr (Eventually.of_forall fun ω => ?_); exact hNcomm _ _
  have hintσ' : Integrable (fun ω => N (σ ω) ω) Q := by
    refine hintσ.congr (Eventually.of_forall fun ω => ?_); exact hNcomm _ _
  have hzeroρ' : ∫ ω, N (ρ ω) ω ∂Q = 0 := by
    rw [← hzeroρ]; exact integral_congr_ae (Eventually.of_forall fun ω => (hNcomm _ _).symm)
  have hzeroσ' : ∫ ω, N (σ ω) ω ∂Q = 0 := by
    rw [← hzeroσ]; exact integral_congr_ae (Eventually.of_forall fun ω => (hNcomm _ _).symm)
  -- the right-hand side
  set R : Ω → ℝ := fun ω => C * A.indicator (fun _ => δ) ω - C * (N (ρ ω) ω - N (σ ω) ω)
    with hRdef
  have hRint : Integrable R Q :=
    (((integrable_const δ).indicator hAm).const_mul C).sub ((hintρ'.sub hintσ').const_mul C)
  have hRval : ∫ ω, R ω ∂Q = C * δ * Q.real A := by
    have h3 : Integrable (fun ω => N (ρ ω) ω - N (σ ω) ω) Q := hintρ'.sub hintσ'
    have h1 : Integrable (fun ω => C * A.indicator (fun _ => δ) ω) Q :=
      ((integrable_const δ).indicator hAm).const_mul C
    have h2 : Integrable (fun ω => C * (N (ρ ω) ω - N (σ ω) ω)) Q := h3.const_mul C
    have e1 : ∫ ω, R ω ∂Q = ∫ ω, C * A.indicator (fun _ => δ) ω ∂Q -
        ∫ ω, C * (N (ρ ω) ω - N (σ ω) ω) ∂Q := integral_sub h1 h2
    have e2 : ∫ ω, (N (ρ ω) ω - N (σ ω) ω) ∂Q = ∫ ω, N (ρ ω) ω ∂Q - ∫ ω, N (σ ω) ω ∂Q :=
      integral_sub hintρ' hintσ'
    rw [e1, integral_const_mul, integral_const_mul, e2, hzeroρ', hzeroσ',
      integral_indicator_const _ hAm, smul_eq_mul]
    ring
  -- the pathwise bound
  have hpath := eq_2_20_path_bound_from M θ hM S t htT.le x η Z J hA
  have hptP : ∀ᵐ ω ∂S.P, A.indicator (fun ω => ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)) ω ≤
        ENNReal.ofReal (R ω) ∧ 0 ≤ R ω := by
    filter_upwards [hpath, hδ] with ω hp hd
    by_cases hω : ω ∈ A
    · have hρω : ρ ω = M.T := by simp only [hρdef, hω, if_true]
      obtain ⟨hi, hle0⟩ := hp (σ ω) (hσb ω).1 (hσb ω).2
      have hle : ∫ r in Icc (σ ω : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
          C * ((M.Lbar θ (σ ω) - M.fwd θ t x η Z J (σ ω) ω) - (N M.T ω - N (σ ω) ω)) := hle0
      have hnn : 0 ≤ ∫ r in Icc (σ ω : ℝ) M.T,
          ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) := by
        refine setIntegral_nonneg measurableSet_Icc fun r hr => ?_
        have hm := mem_aux (Icc_subset_Icc (show ((t : ℝ)) ≤ σ ω by
          exact_mod_cast (hσb ω).1) le_rfl hr)
        have := (hηb _ hm.1 hm.2.1 ω).2
        nlinarith [sq_nonneg (Z r.toNNReal ω)]
      have hRω : R ω = C * δ - C * (N M.T ω - N (σ ω) ω) := by
        simp only [hRdef, hρω, indicator_of_mem hω]
      have hkey : ∫ r in Icc (σ ω : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
          ≤ R ω := by
        rw [hRω]
        have := mul_le_mul_of_nonneg_left (hd hω) hC.le
        nlinarith
      rw [indicator_of_mem hω]
      refine ⟨?_, hnn.trans hkey⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hi]
      · exact ENNReal.ofReal_le_ofReal hkey
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun r hr => ?_
        have hm := mem_aux (Icc_subset_Icc (show ((t : ℝ)) ≤ σ ω by
          exact_mod_cast (hσb ω).1) le_rfl hr)
        have := (hηb _ hm.1 hm.2.1 ω).2
        simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (Z r.toNNReal ω)]
    · have hρω : ρ ω = σ ω := by simp only [hρdef, hω, if_false]
      rw [indicator_of_notMem hω]
      have : R ω = 0 := by simp only [hRdef, hρω, indicator_of_notMem hω]; ring
      rw [this]; simp
  have hptQ : ∀ᵐ ω ∂Q, A.indicator (fun ω => ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)) ω ≤
        ENNReal.ofReal (R ω) ∧ 0 ≤ R ω := hac.ae_le hptP
  rw [← lintegral_indicator hAm]
  calc ∫⁻ ω, A.indicator (fun ω => ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)) ω ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (R ω) ∂Q := lintegral_mono_ae (hptQ.mono fun ω h => h.1)
    _ = ENNReal.ofReal (∫ ω, R ω ∂Q) :=
        (ofReal_integral_eq_lintegral_ofReal hRint (hptQ.mono fun ω h => h.2)).symm
    _ = ENNReal.ofReal (C * δ) * Q A := by
        rw [hRval, ENNReal.ofReal_mul (by positivity), ofReal_measureReal (measure_ne_top Q A)]

end R220
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T)
    {A : Set Ω} (hAσ : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω < s}))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂S.P, ω ∈ A → M.Lbar θ (σ ω) - M.fwd θ t x η Z J (σ ω) ω ≤ δ) :
    ∫⁻ ω in A, ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ∂volume
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
      ≤ ENNReal.ofReal ((2 * M.Λ₀ ^ 3 + M.Λ₀) * δ) *
        M.girsanov S t (M.alpha (fun _ _ => θ) Z) I A :=
  DynPrincipalAgent.HJB.R220.a_priori_from M θ hM S t htT x η Z J I hA hI hIc hσ hσb hAσ hδ0 hδ
