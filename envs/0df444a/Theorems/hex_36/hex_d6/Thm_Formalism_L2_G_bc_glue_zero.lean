-- Prove2me | Theorems.hex_36.hex_d6.Thm_Formalism_L2_G_bc_glue_zero
-- name    : Formalism.L2.G.bc_glue_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:29:17.231816+00:00
-- url     : https://prove2.me/theorems/36d62329-e244-55ad-b512-d411441958ea
-- title:
--   G: bc glue zero
-- statement:
--   The G construction uses the bc glue zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L39-L43

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (ε : A)

theorem Formalism.L2.G.bc_glue_zero (hε : ε * ε = ε) {B : Type} [CommRing B] (φ : A →+* B) (h0 : φ ε = 0) (g h : GL n A) :
    bc φ (glue ε hε (g, h)) = bc φ g := by sorry
