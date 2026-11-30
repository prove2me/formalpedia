-- Prove2me | solution 1 for GlobalTheory.Doubling.gram_hdbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:40.714718+00:00
-- url     : https://prove2.me/submissions/411252e3-f2f9-4cfc-a3d5-5e52abe6a3c3

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Theorems.hex_09.hex_92.Thm_GlobalTheory_Doubling_gram_hneg
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_Doubling_gram_hsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.Doubling
theorem _root_.solution (V : HSpace E) : (hdbl V).gram = dblGram finSumFinEquiv V.gram := by
  show (hsum V (hneg V)).gram = _
  rw [gram_hsum, gram_hneg]
  rfl
end GlobalTheory.Doubling
