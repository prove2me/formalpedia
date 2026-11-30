-- Prove2me | solution 1 for P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:08:09.023803+00:00
-- url     : https://prove2.me/submissions/e202fa0f-a26e-43f2-99f8-9c385769edd2

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssocStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_fc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLCommStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ListProd
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.ListProd
theorem _root_.solution (p : ℕ × ℕ) (L : List (ℕ × ℕ)) : deg (p :: L) = p.1 + deg L := by
  simp [deg]
end GlobalTheory.Shin.ListProd
