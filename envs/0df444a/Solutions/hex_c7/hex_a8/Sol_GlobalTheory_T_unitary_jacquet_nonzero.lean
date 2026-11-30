-- Prove2me | solution 1 for GlobalTheory.T.unitary_jacquet_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:13.314508+00:00
-- url     : https://prove2.me/submissions/f674600f-ed4a-4aff-9ffd-5f18a37b69bf

import Mathlib
import Definitions.hex_44.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzero
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_70.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzeroStatement
import Theorems.hex_90.hex_fb.Thm_GlobalTheory_CompanionTheory_JacSph_jacNeU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SphericalProduct.JacNeU := by
  first | exact @GlobalTheory.CompanionTheory.JacSph.jacNeU | exact GlobalTheory.CompanionTheory.JacSph.jacNeU | (intros; apply GlobalTheory.CompanionTheory.JacSph.jacNeU <;> assumption)
end _root_.GlobalTheory.T
