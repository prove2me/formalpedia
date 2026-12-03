-- Prove2me | solution 1 for GlobalTheory.T.real_tower_nef_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:45:55.574341+00:00
-- url     : https://prove2.me/submissions/79a3b430-7224-4fb8-9436-38cfb0281644

import Mathlib
import Definitions.hex_ac.hex_19.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneral
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_bb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneralStatement
import Theorems.hex_91.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_rt_nefgen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PB.NefPol → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (R : RealTower T), R.Smooth → R.Flat → ∀ B c, (∀ lam : Wt Ψ N, Dominant lam → (T.M B c).NefGen lam 0) ∧ (T.M B c).NefGen 0 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.rt_nefgen | exact GlobalTheory.CompanionTheory.Ar.Top.rt_nefgen | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.rt_nefgen <;> assumption)
end _root_.GlobalTheory.T
