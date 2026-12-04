-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.absVanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:43.589496+00:00
-- url     : https://prove2.me/submissions/0d549428-5bce-48b8-b173-c6c6c88d5624

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_2a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarQK
import Definitions.hex_05.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapWithDensityEqOfScale
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Theorems.hex_14.hex_2a.Thm_GlobalTheory_CompanionTheory_QuotVan_absVanish_of
import Theorems.hex_4e.hex_7f.Thm_GlobalTheory_CompanionTheory_QuotVan_haarNM
import Theorems.hex_e9.hex_65.Thm_GlobalTheory_CompanionTheory_QuotVan_haarQK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
namespace GlobalTheory.CompanionTheory.QuotVan
theorem _root_.solution : AbsVanish := absVanish_of haarQK haarNM
end GlobalTheory.CompanionTheory.QuotVan
