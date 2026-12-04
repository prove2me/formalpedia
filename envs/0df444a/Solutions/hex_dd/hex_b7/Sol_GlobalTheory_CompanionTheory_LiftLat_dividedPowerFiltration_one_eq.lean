-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.dividedPowerFiltration_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:06.916798+00:00
-- url     : https://prove2.me/submissions/8033417b-88ec-47e6-aec1-3da94db8919f

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_8e.hex_c6.Thm_GlobalTheory_CompanionTheory_DPFil_dividedPowerFiltration_one_le
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_CompanionTheory_DPFil_dpow_mem_pdP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution {J : Ideal R} (δ : DividedPowers J) : pdP δ 1 = J := by
  refine le_antisymm (DPFil.dividedPowerFiltration_one_le δ) fun x hx => ?_
  have h := DPFil.dpow_mem_pdP δ 1 hx
  rwa [δ.dpow_one hx] at h
end GlobalTheory.CompanionTheory.LiftLat
