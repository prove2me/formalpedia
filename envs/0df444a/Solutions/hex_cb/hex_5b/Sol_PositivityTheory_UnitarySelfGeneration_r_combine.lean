-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.r_combine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:29.284518+00:00
-- url     : https://prove2.me/submissions/ebedc76a-c88a-400b-a6df-d4455b277b3b

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_76.hex_0b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RSnc
import Definitions.hex_02.hex_d7.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_REnlarge
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Theorems.hex_1b.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_RC_section_pull
import Theorems.hex_82.hex_10.Thm_PositivityTheory_UnitarySelfGeneration_RC_section_mul
import Theorems.hex_1a.hex_ff.Thm_PositivityTheory_UnitarySelfGeneration_RC_log_mul_le
import Theorems.hex_02.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_RC_log_mul_eq
import Theorems.hex_de.hex_57.Thm_PositivityTheory_UnitarySelfGeneration_RC_exists_scale
import Theorems.hex_36.hex_6c.Thm_PositivityTheory_UnitarySelfGeneration_RC_exists_line
import Theorems.hex_c7.hex_10.Thm_PositivityTheory_UnitarySelfGeneration_RC_one
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_e5.hex_e3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_eval_ne_so
import Theorems.hex_5c.hex_bd.Thm_PositivityTheory_UnitarySelfGeneration_r_snc
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_ac.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSection_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open RC HolomorphicMinorCharts
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : PullbackStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (D : ℕ) (R : AnLogRes P J D) (Amp : HermLine ι) (β : MRing ι) (b : K → ℕ) (σ : Type) [Fintype σ] (S₁ S₂ : AnSys D σ) (π₁ : R.X → S₁.X) (π₂ : R.X → S₂.X) (h₁ : HoloMap R.A S₁.A π₁) (h₂ : HoloMap R.A S₂.A π₂), IsPotential R.A (potOf R Amp) → IsPosPot R.A (potOf R Amp) → IsMultiHomog β b → β ∉ P → (∀ z ∈ mcPts P, evC z β = 0 → z ∈ mcPts J) → (∀ x, π₁ x ∈ bdry S₁.s → evC (R.lift x x) β = 0) → (∀ x, π₂ x ∈ bdry S₂.s → evC (R.lift x x) β = 0) → ∃ (L : LocPot R.X) (s : R.X → R.X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set R.X) (C₅ C t₀ : ℝ), IsPotential R.A L ∧ IsSection R.A L s ∧ IsSNC R.A L s m W ∧ (∀ y, logNormSec L s y ≤ 0) ∧ (∀ x, x ∈ bdry s ↔ evC (R.lift x x) β = 0) ∧ t₀ ≤ S₁.t₀ ∧ t₀ ≤ S₂.t₀ ∧ (∀ a, IsSingWeight R.A L s ((S₁.th a).pullback π₁ h₁.1) (S₁.ph a ∘ π₁) C₅ ∧ IsRegFamily R.A (potOf R Amp) L s ((S₁.th a).pullback π₁ h₁.1) (S₁.ph a ∘ π₁) (fun t => S₁.phT a t ∘ π₁) C t₀ ∧ IsRegFamilyC2 R.A s (S₁.ph a ∘ π₁) (fun t => S₁.phT a t ∘ π₁)) ∧ ∀ a, IsSingWeight R.A L s ((S₂.th a).pullback π₂ h₂.1) (S₂.ph a ∘ π₂) C₅ ∧ IsRegFamily R.A (potOf R Amp) L s ((S₂.th a).pullback π₂ h₂.1) (S₂.ph a ∘ π₂) (fun t => S₂.phT a t ∘ π₂) C t₀ ∧ IsRegFamilyC2 R.A s (S₂.ph a ∘ π₂) (fun t => S₂.phT a t ∘ π₂) := by
  intro hPull K _ ι _ P J D R Amp β b σ _ S₁ S₂ π₁ π₂ h₁ h₂ hΘ hΘ' hβ hβP hβJ hb₁ hb₂
  obtain ⟨n₀, m₀, W₀, hsnc₀⟩ := R.snc β b hβP hβ hβJ
  have hsnc : ∀ (L : LocPot R.X) (s : R.X → R.X → ℂ), IsPotential R.A L → IsSection R.A L s →
      (∀ x ∈ bdry s, evC (R.lift x x) β = 0) → ∃ (n : ℕ) (m : Fin n → ℕ) (W : Fin n → Set R.X), IsSNC R.A L s m W :=
    fun L s hL hs hb => r_snc D R.X R.A _ _ n₀ m₀ W₀ L s hsnc₀ hL hs hb
      fun x x' y hy => eval_ne_so hβ (R.compat x x' y hy)
  obtain ⟨Lb, hLb, hLa⟩ := exists_line (ι := ι) fun k => (b k : ℤ)
  obtain ⟨L₃, p₃, s₃, l₃⟩ := exists_scale (isPotential_potOf R hLb)
    (isSection_lift R (A := Lb) (s := β) ⟨b, fun k => congrFun hLa k, hβ, hβP⟩)
  have p₁ := isPotentialPullback S₁.A R.A π₁ h₁ _ S₁.potL
  have p₂ := isPotentialPullback S₂.A R.A π₂ h₂ _ S₂.potL
  have s₁ := section_pull h₁ S₁.sec
  have s₂ := section_pull h₂ S₂.sec
  have l₁ : ∀ y, logNormSec (S₁.L.pullback π₁ h₁.1) (fun x y => S₁.s (π₁ x) (π₁ y)) y ≤ 0 :=
    fun y => S₁.norm_le (π₁ y)
  have l₂ : ∀ y, logNormSec (S₂.L.pullback π₂ h₂.1) (fun x y => S₂.s (π₂ x) (π₂ y)) y ≤ 0 :=
    fun y => S₂.norm_le (π₂ y)
  obtain ⟨n₁, m₁, W₁, c₁⟩ := hsnc _ _ p₁ s₁ hb₁
  obtain ⟨n₂, m₂, W₂, c₂⟩ := hsnc _ _ p₂ s₂ hb₂
  have p := isPotentialAdd R.A _ _ (isPotentialAdd R.A _ _ p₁ p₂) p₃
  have sec := section_mul (section_mul s₁ s₂) s₃
  set L := S₁.L.pullback π₁ h₁.1 + S₂.L.pullback π₂ h₂.1 + L₃ with hL
  set s : R.X → R.X → ℂ := fun x y => S₁.s (π₁ x) (π₁ y) * S₂.s (π₂ x) (π₂ y) *
    eval (R.lift x y) (map (Int.castRingHom ℂ) β) with hs
  have hbd : ∀ x, x ∈ bdry s ↔ evC (R.lift x x) β = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => mul_eq_zero_of_right _ h⟩
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hb₁ x h
      · exact hb₂ x h
    · exact h
  obtain ⟨n, m, W, c⟩ := hsnc L s p sec fun x => (hbd x).mp
  have hlog : ∀ y, y ∉ bdry s → logNormSec L s y =
      logNormSec (S₁.L.pullback π₁ h₁.1) (fun x y => S₁.s (π₁ x) (π₁ y)) y +
      logNormSec (S₂.L.pullback π₂ h₂.1) (fun x y => S₂.s (π₂ x) (π₂ y)) y +
      logNormSec L₃ (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) β)) y := fun y hy => by
    have h0 : S₁.s (π₁ y) (π₁ y) * S₂.s (π₂ y) (π₂ y) * eval (R.lift y y) (map (Int.castRingHom ℂ) β) ≠ 0 := hy
    rw [← log_mul_eq (s := fun x y => S₁.s (π₁ x) (π₁ y)) (s' := fun x y => S₂.s (π₂ x) (π₂ y))
      (left_ne_zero_of_mul h0)]
    exact log_mul_eq (s := fun x y => S₁.s (π₁ x) (π₁ y) * S₂.s (π₂ x) (π₂ y))
      (s' := fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) β)) hy
  choose C₁ t₁ ht₁ H₁ using one hPull hΘ hΘ' S₁ h₁ c₁ (L := L) (s := s) (fun x hx => (hbd x).mpr (hb₁ x hx))
    fun y hy => by
      have := hlog y hy
      have := l₂ y
      have := l₃ y
      unfold rW
      linarith
  choose C₂ t₂ ht₂ H₂ using one hPull hΘ hΘ' S₂ h₂ c₂ (L := L) (s := s) (fun x hx => (hbd x).mpr (hb₂ x hx))
    fun y hy => by
      have := hlog y hy
      have := l₁ y
      have := l₃ y
      unfold rW
      linarith
  obtain ⟨δ, hδ, hδe, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.exp (-1) ∧ (∀ a, δ ≤ t₁ a) ∧ ∀ a, δ ≤ t₂ a := by
    have e0 : ∀ t : ℝ, 0 < t → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ t := fun t ht => by
      filter_upwards [Ioc_mem_nhdsGT ht] with δ h using h.2
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((e0 _ (Real.exp_pos _)).and
      ((eventually_all.mpr fun a => e0 _ (ht₁ a)).and (eventually_all.mpr fun a => e0 _ (ht₂ a))))).exists
  have hpos : σ → 0 < min (min S₁.t₀ S₂.t₀) δ := fun a => lt_min (lt_min (S₁.reg a).1 (S₂.reg a).1) hδ
  have n1 : 0 ≤ ∑ a, |C₁ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∑ a, |C₂ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L, s, n, m, W, max (max S₁.C₅ S₂.C₅) 0, ∑ a, |C₁ a| + ∑ a, |C₂ a|, min (min S₁.t₀ S₂.t₀) δ, p, sec, c,
    log_mul_le (log_mul_le l₁ l₂) l₃, hbd, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun a => H₁ a _ _ _ (le_max_right _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) ?_ (hpos a) ((min_le_right _ _).trans (hδ₁ a))
      ((min_le_right _ _).trans hδe), fun a => H₂ a _ _ _ (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)) ?_ (hpos a) ((min_le_right _ _).trans (hδ₂ a))
      ((min_le_right _ _).trans hδe)⟩
  · have := Finset.single_le_sum (f := fun a => |C₁ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
  · have := Finset.single_le_sum (f := fun a => |C₂ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
end PositivityTheory.UnitarySelfGeneration
