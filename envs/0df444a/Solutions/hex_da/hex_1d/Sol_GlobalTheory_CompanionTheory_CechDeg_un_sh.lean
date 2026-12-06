-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechDeg.un_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:31:06.834814+00:00
-- url     : https://prove2.me/submissions/f0676214-01aa-4c17-8316-81272f7b5673

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechDeg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w w'
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CechDeg
theorem _root_.solution (K : DCx.{w} R) (x : ∀ p q, K.X p q) (h : ∀ q, x 0 q = 0) : un K (sh K x) = x := by
  funext p q
  rcases p with _ | p
  · exact (h q).symm
  · rfl
end GlobalTheory.CompanionTheory.CechDeg
