-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:36.686121+00:00
-- url     : https://prove2.me/submissions/bf0f14ed-9aab-49fe-bd6c-36ae2587003d

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_f7.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
import Theorems.hex_f3.hex_d2.Thm_P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632
import Theorems.hex_40.hex_a3.Thm_P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18
import Theorems.hex_07.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__log_h_smul_ecd4ad08f2cc
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (L : HermLine J) {U : Set X} (hU : IsOpen U) {s s' : X → (Σ k, J k) → ℂ}
    (hs : ∀ p, A.HoloOn U fun y => s y p) (hs' : ∀ p, A.HoloOn U fun y => s' y p) (hne : ∀ y ∈ U, ∀ k, ∃ i, s' y ⟨k, i⟩ ≠ 0)
    (ho : ∀ y ∈ U, SameOrbit (s y) (s' y)) {x : X} (hx : x ∈ U) :
    LocRe A (fun y => Real.log (L.h (s y)) - Real.log (L.h (s' y))) x := by
  choose i hi using hne x hx
  have hi' : ∀ k, s x ⟨k, i k⟩ ≠ 0 := fun k => by
    obtain ⟨c, hc, e⟩ := ho x hx
    rw [e]
    exact mul_ne_zero (hc k) (hi k)
  have h1 := LocRe.sum (A := A) Finset.univ (x := x) (u := fun k y => (L.a k : ℝ) *
      (Real.log ‖s y ⟨k, i k⟩‖ + -1 * Real.log ‖s' y ⟨k, i k⟩‖)) fun k _ =>
    ((LocRe.log hU (hs _) hx (hi' k)).add ((LocRe.log hU (hs' _) hx (hi k)).mul _)).mul _
  refine h1.congr ?_
  filter_upwards [hU.mem_nhds hx, eventually_all.2 fun k => (holo_cont (hs' ⟨k, i k⟩) hx).eventually_ne (hi k)] with y hy hy'
  obtain ⟨c, hc, e⟩ := ho y hy
  rw [e, log_h_smul L hc (hne y hy), add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hc k)) (norm_ne_zero_iff.2 (hy' k))]
  ring
end LevelTowerAlt.Comparison₂
