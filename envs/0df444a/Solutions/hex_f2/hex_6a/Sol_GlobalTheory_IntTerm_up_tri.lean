-- Prove2me | solution 1 for GlobalTheory.IntTerm.up_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:18:58.206149+00:00
-- url     : https://prove2.me/submissions/e7969ea8-ac0b-4005-bdff-bc7561d2f86d

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (h : IsUp u) : u.BlockTriangular id := fun i j hij => (h i j).1 hij
end GlobalTheory.IntTerm
