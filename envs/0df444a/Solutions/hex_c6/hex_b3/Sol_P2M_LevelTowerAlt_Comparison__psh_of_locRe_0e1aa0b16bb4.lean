-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__psh_of_locRe_0e1aa0b16bb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:38.029658+00:00
-- url     : https://prove2.me/submissions/5aea6a94-76fe-4809-bc44-8f84cca2abd5

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_PshPull_isPsh_pull
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_90.hex_84.Thm_ReciprocityTheory_AnForm_M_holoMap_id
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr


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
theorem _root_.solution {P Q : LocPot X} (hP : IsPotential A P) (hQ : IsPotential A Q)
    (h : ∀ x, LocRe A (fun y => P.φ x y - Q.φ x y) x) (hq : IsPsh A Q) : IsPsh A P := by
  have hz : A.Smooth (fun _ : X => (0 : ℝ)) := fun j => contDiffOn_const
  have h1 := (PshPull.isPsh_pull e e X X A A id (holoMap_id A) P Q (fun _ => 0) hP hQ hz (fun x _ => h x)).1
    (TailBoundAlt.isPsh_congr A _ _ hq (fun x y hy => hy.1) (by funext x y; exact add_zero _))
  exact TailBoundAlt.isPsh_congr A _ _ h1 (fun x y hy => ⟨hy, trivial⟩) (by funext x y; exact (add_zero _).symm)
end LevelTowerAlt.Comparison₂
