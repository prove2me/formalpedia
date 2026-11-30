-- Prove2me | solution 1 for GlobalTheory.T.one_vector_formula_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:27:41.606769+00:00
-- url     : https://prove2.me/submissions/6824740b-d333-42f8-b1b5-6619499d375b

import Mathlib
import Definitions.hex_59.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneVectorFormulaOfParts
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_f3.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneVectorFormulaOfPartsStatement
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_CompanionTheory_Mass_anisotropic_binary_one_vector_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Prop1 → Simil → Hasse → Cnt → E1 := by
  first | exact @GlobalTheory.CompanionTheory.Mass.anisotropic_binary_one_vector_formula | exact GlobalTheory.CompanionTheory.Mass.anisotropic_binary_one_vector_formula | (intros; apply GlobalTheory.CompanionTheory.Mass.anisotropic_binary_one_vector_formula <;> assumption)
end _root_.GlobalTheory.T
