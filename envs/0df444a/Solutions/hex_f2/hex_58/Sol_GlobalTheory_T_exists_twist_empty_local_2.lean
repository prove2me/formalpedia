-- Prove2me | solution 2 for GlobalTheory.T.exists_twist_empty_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:51.184761+00:00
-- url     : https://prove2.me/submissions/044bfd8d-d3fa-4eea-a294-21c06f2ee93a

import Mathlib
import Definitions.hex_a0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocal
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Theorems.hex_ee.hex_86.Thm_GlobalTheory_MemN_exists_nTw_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (nd : NData B.R B.host W.what₂), IsEmpty nd.Loc → ∃ tw : NTw B.R B.host W.what₂ B.LL0 nd, IsEmpty tw.Tw := by
  first | exact @GlobalTheory.MemN.exists_nTw_empty | exact GlobalTheory.MemN.exists_nTw_empty | (intros; apply GlobalTheory.MemN.exists_nTw_empty <;> assumption)
end _root_.GlobalTheory.T
