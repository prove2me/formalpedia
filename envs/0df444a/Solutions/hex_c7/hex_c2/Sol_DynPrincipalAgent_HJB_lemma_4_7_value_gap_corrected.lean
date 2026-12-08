-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_value_gap_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:01:11.402618+00:00
-- url     : https://prove2.me/submissions/446914e0-05ed-463f-adea-601603a580fb

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_87.hex_34.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_prob
import Theorems.hex_6a.hex_aa.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_inclusion
import Theorems.hex_a2.hex_72.Thm_DynPrincipalAgent_HJB_lemma_4_7_quit_prob
import Theorems.hex_37.hex_17.Thm_DynPrincipalAgent_HJB_exp_bounded_unit_mean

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
namespace Q47i

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- A lower bound for a set integral that holds without integrability (the junk value is `0`). -/
lemma int_ge {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hf : ∀ r ∈ Icc a b, -c ≤ f r) :
    -(c * (b - a)) ≤ ∫ r in Icc a b, f r := by
  by_cases hi : IntegrableOn f (Icc a b)
  · have := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -c)) hi
      measurableSet_Icc hf
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at this
    linarith
  · rw [integral_undef hi]; nlinarith

/-- An upper bound for a set integral that holds without integrability. -/
lemma int_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hf : ∀ r ∈ Icc a b, f r ≤ c) :
    ∫ r in Icc a b, f r ≤ c * (b - a) := by
  have := int_ge hab hc (f := fun r => -f r) fun r hr => by linarith [hf r hr]
  rw [integral_neg] at this; linarith

/-- **Proof of Lemma 4.7, p. 42: the case split on `{τ ≤ t + δ}` and `{τ > t + δ}`.** Let `g` be bounded
by `K` on `[0, T]` with a nondecreasing modulus of continuity `ρ₀`, let `t + 2δ ≤ T`, and let the
payoff of the contract of Lemma 4.7 on a path be
`P = g(τ) + ∫_t^τ [I^h(θ; s, 1) − C₀] ds` if `τ ≤ T − δ`, and
`P = ∫_t^{T−δ} [I^h(θ; s, 1) − C₀] ds − ∫_{T−δ}^T η̄_s ds` otherwise, with `η̄ ≤ C₀`.
Then for every probability measure `μ`,
`𝔼^μ[(g(t) − P)^+] ≤ ρ₀(δ) + (Λ₀ + C₀) δ + (2K + (Λ₀ + 2C₀) T) μ(τ > t + δ)`. -/
theorem payoff_gap (hM : M.A22) (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (htδ : t + 2 * δ ≤ M.T)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ∂μ
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
        ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) * μ {ω | t + δ < τ ω} := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hc : 0 ≤ M.Λ₀ + M.C₀ := by linarith
  -- the running reward is bounded below by `−(Λ₀ + C₀)` on `[0, T]`
  have hIh : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M.T →
      -((M.Λ₀ + M.C₀) * (b - a)) ≤ ∫ r in Icc a b, (M.Ih θ r 1 - M.C₀) := by
    intro a b ha hab hb
    refine int_ge hab hc fun r hr => ?_
    have := L25.Ih_bound M θ hM ⟨ha.trans hr.1, hr.2.trans hb⟩ 1
    rw [abs_one, mul_one] at this
    linarith [(abs_le.1 this).1]
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht, by linarith⟩ t ⟨ht, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ.le) hδ.le)
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ≤
      ENNReal.ofReal A + ENNReal.ofReal B * {ω | t + δ < τ ω}.indicator 1 ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hτ ω
    have hgt := (abs_le.1 (hgK t ⟨ht, by linarith⟩))
    -- the bound valid on every path
    have hall : g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r) ≤ B := by
      split_ifs with hτT
      · have hgτ := (abs_le.1 (hgK (τ ω) ⟨ht.trans h1, h2⟩))
        have := hIh t (τ ω) ht h1 h2
        have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        nlinarith
      · have := hIh t ((M.T : ℝ) - δ) ht (by linarith) (by linarith)
        have hη := int_le (by linarith : (M.T : ℝ) - δ ≤ M.T) hC.le (hηb ω)
        have : (M.Λ₀ + M.C₀) * ((M.T : ℝ) - δ - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        have : M.C₀ * ((M.T : ℝ) - (M.T - δ)) ≤ M.C₀ * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        nlinarith
    by_cases hS : t + δ < τ ω
    · rw [indicator_of_mem (show ω ∈ {ω | t + δ < τ ω} from hS), Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_le_ofReal hall).trans le_add_self
    · rw [indicator_of_notMem (show ω ∉ {ω | t + δ < τ ω} from hS), mul_zero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [not_lt] at hS
      have hτT : τ ω ≤ (M.T : ℝ) - δ := by linarith
      rw [if_pos hτT]
      have hg := hgρ t ⟨ht, by linarith⟩ (τ ω) ⟨ht.trans h1, h2⟩
      rw [abs_sub_comm t, abs_of_nonneg (by linarith : 0 ≤ τ ω - t)] at hg
      have hm := hρ (mem_Ici.2 (by linarith : (0 : ℝ) ≤ τ ω - t)) (mem_Ici.2 hδ.le)
        (by linarith : τ ω - t ≤ δ)
      have := hIh t (τ ω) ht h1 h2
      have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith [(abs_le.1 hg).2]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal A + ENNReal.ofReal B * {ω | t + δ < τ ω}.indicator 1 ω) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, {ω | t + δ < τ ω}.indicator 1 ω ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        exact lintegral_indicator_one_le _

end Q47i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47m

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Corrected Lemma 4.7.** The contract `(C₀, 1)` is stopped at the first of: the quitting time `τ`
(hitting `L̲^θ`), the hitting time `τ̄` of the upper barrier `L̄^θ`, and `T_δ`. After `τ̄` it continues
with `(C₀, 0)` (staying at `L̄^θ`), after `T_δ` with a payment `η̄ ≤ C₀`. The loss with respect to an
outside option `g` (bounded by `K`, modulus `ρ₀`) is `O(ρ₀(δ) + √δ)` under `ℙ^{θ,1}`. -/
theorem value_gap_corrected (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω]
    (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1)
    (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t -
        (if (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω : ℝ) ≤ (M.T : ℝ) - δ ∧
            M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω ≤
              hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω then
          g (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω) +
            ∫ r in Icc (t : ℝ) (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω),
              (M.Ih θ r 1 - M.C₀)
        else if ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ) ≤
              (M.T : ℝ) - δ then
          (∫ r in Icc (t : ℝ) ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ),
              (M.Ih θ r 1 - M.C₀)) -
            M.C₀ * ((M.T : ℝ) - ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ))
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r))
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I)
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
          (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
          ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
            Real.sqrt δ +
           Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htT : t ≤ M.T := by
    have : (t : ℝ) ≤ M.T := by linarith
    exact_mod_cast this
  have htδ1 : t + δ ≤ M.T := by
    have : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I with hQ
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    rw [hQ, Model.girsanov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine exp_bounded_unit_mean S t M.T htT _ I M.Λ₀ (fun r _ hr ω => ?_) hI
    have := L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ 1
    simpa [Model.alpha] using this
  set τ := M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B with hτdef
  set τu := hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
    M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T with hτudef
  set a : ℝ := 1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ with hadef
  set U := {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω -
    ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} with hU
  set S1 := {ω | t + δ < τ ω} with hS1
  set bad := S1 ∪ U with hbad
  have hB : 0 ≤ 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T := by
    have := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩); positivity
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hc : 0 ≤ M.Λ₀ + M.C₀ := by linarith
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht0, by linarith⟩ t ⟨ht0, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ'.le) hδ'.le)
  have hIh : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M.T →
      -((M.Λ₀ + M.C₀) * (b - a)) ≤ ∫ r in Icc a b, (M.Ih θ r 1 - M.C₀) := by
    intro a b ha hab hb
    refine Q47i.int_ge hab hc fun r hr => ?_
    have := L25.Ih_bound M θ hM ⟨ha.trans hr.1, hr.2.trans hb⟩ 1
    rw [abs_one, mul_one] at this
    linarith [(abs_le.1 this).1]
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T
  have hA : 0 ≤ A := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (g t -
        (if (τ ω : ℝ) ≤ (M.T : ℝ) - δ ∧ τ ω ≤ τu ω then
          g (τ ω) + ∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀)
        else if (τu ω : ℝ) ≤ (M.T : ℝ) - δ then
          (∫ r in Icc (t : ℝ) (τu ω), (M.Ih θ r 1 - M.C₀)) - M.C₀ * ((M.T : ℝ) - (τu ω : ℝ))
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ≤
      ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω := by
    intro ω
    have h1 : (t : ℝ) ≤ τ ω := by exact_mod_cast (le_hittingBtwn htT ω : t ≤ τ ω)
    have h2 : (τ ω : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : τ ω ≤ M.T)
    have h1u : (t : ℝ) ≤ τu ω := by exact_mod_cast (le_hittingBtwn htT ω : t ≤ τu ω)
    have h2u : (τu ω : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : τu ω ≤ M.T)
    have hgt := abs_le.1 (hgK t ⟨ht0, by linarith⟩)
    -- the bound valid on every path
    have hall : g t - (if (τ ω : ℝ) ≤ (M.T : ℝ) - δ ∧ τ ω ≤ τu ω then
          g (τ ω) + ∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀)
        else if (τu ω : ℝ) ≤ (M.T : ℝ) - δ then
          (∫ r in Icc (t : ℝ) (τu ω), (M.Ih θ r 1 - M.C₀)) - M.C₀ * ((M.T : ℝ) - (τu ω : ℝ))
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r) ≤ B := by
      split_ifs with hA1 hA2
      · have hgτ := abs_le.1 (hgK (τ ω) ⟨ht0.trans h1, h2⟩)
        have := hIh t (τ ω) ht0 h1 h2
        have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        nlinarith
      · have := hIh t (τu ω) ht0 h1u h2u
        have : (M.Λ₀ + M.C₀) * (τu ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        have : M.C₀ * ((M.T : ℝ) - τu ω) ≤ M.C₀ * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        nlinarith
      · have := hIh t ((M.T : ℝ) - δ) ht0 (by linarith) (by linarith)
        have hη := Q47i.int_le (by linarith : (M.T : ℝ) - δ ≤ M.T) hC.le (hηb ω)
        have : (M.Λ₀ + M.C₀) * ((M.T : ℝ) - δ - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        have : M.C₀ * ((M.T : ℝ) - (M.T - δ)) ≤ M.C₀ * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        nlinarith
    by_cases hb : ω ∈ bad
    · rw [indicator_of_mem hb, Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_le_ofReal hall).trans le_add_self
    · rw [indicator_of_notMem hb, mul_zero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hτδ : (τ ω : ℝ) ≤ t + δ := by
        by_contra hcon
        refine hb (Or.inl ?_)
        simp only [hS1, mem_setOf_eq]
        have : ((t + δ : ℝ≥0) : ℝ) < τ ω := by push_cast; linarith
        exact_mod_cast this
      have hτu : τ ω ≤ τu ω := by
        by_contra hcon
        rw [not_le] at hcon
        have hlt := (hittingBtwn_lt_iff (τ ω) (hittingBtwn_le ω : τ ω ≤ M.T)).1 hcon
        obtain ⟨j, hj, hju⟩ := hlt
        refine hb (Or.inr ⟨j, ⟨hj.1, ?_⟩, ?_⟩)
        · have : (j : ℝ) ≤ t + δ := le_trans (by exact_mod_cast hj.2.le) hτδ
          exact_mod_cast this
        · have hjδ : (j : ℝ) ≤ t + δ := le_trans (by exact_mod_cast hj.2.le) hτδ
          have hup : M.Lbar θ j ≤ M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B j ω := by
            have := mem_Iic.1 hju; linarith
          have := lemma_4_7_upper_inclusion M θ hM h31 t δ x hx (by linarith) S.B ω j hj.1 hjδ hup
          simp only [hadef]; linarith
      rw [if_pos ⟨by linarith, hτu⟩]
      have hg := hgρ t ⟨ht0, by linarith⟩ (τ ω) ⟨ht0.trans h1, h2⟩
      rw [abs_sub_comm (t : ℝ), abs_of_nonneg (by linarith : 0 ≤ (τ ω : ℝ) - t)] at hg
      have hm := hρ (mem_Ici.2 (by linarith : (0 : ℝ) ≤ τ ω - t)) (mem_Ici.2 hδ'.le)
        (by linarith : (τ ω : ℝ) - t ≤ δ)
      have := hIh t (τ ω) ht0 h1 h2
      have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith [(abs_le.1 hg).2]
  -- integrate
  have hq := lemma_4_7_quit_prob M θ hM h31 S t δ hδ hδ1 htδ1 I hI x hx
  have hapos : M.Λ₀ * δ < a := by simp only [hadef]; nlinarith
  have hu := lemma_4_7_upper_prob M θ hM S t δ hδ htδ1 I hI a hapos
  have hden : a - M.Λ₀ * δ = 1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ := by simp only [hadef]; ring
  rw [hden] at hu
  have hΛ1 := h31.Λ₁_pos
  have hd2 : 0 < 1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ := by linarith
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω) ∂Q :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, bad.indicator 1 ω ∂Q := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B * (Q S1 + Q U) := by
        gcongr
        exact (lintegral_indicator_one_le _).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B *
          (ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
            Real.sqrt δ) +
           ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_add hA (by positivity)]

end Q47m
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω]
    (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1)
    (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t -
        (if (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω : ℝ) ≤ (M.T : ℝ) - δ ∧
            M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω ≤
              hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω then
          g (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω) +
            ∫ r in Icc (t : ℝ) (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω),
              (M.Ih θ r 1 - M.C₀)
        else if ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ) ≤
              (M.T : ℝ) - δ then
          (∫ r in Icc (t : ℝ) ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ),
              (M.Ih θ r 1 - M.C₀)) -
            M.C₀ * ((M.T : ℝ) - ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ))
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r))
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I)
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
          (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
          ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
            Real.sqrt δ +
           Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) :=
  DynPrincipalAgent.HJB.Q47m.value_gap_corrected M θ hM h31 S t δ hδ hδ1 htδ hδs I hI x hx g ρ₀ K hgK hgρ hρ ηb hηb
