-- Prove2me | Theorems.hex_1f.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramP_eq
-- name    : Formalism.L2.GlobalTheoryTheory.Br.gramP_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:52:35.24399+00:00
-- url     : https://prove2.me/theorems/1f510c68-9a41-5e8a-a755-23490fd4b820
-- title:
--   Br: gram P eq
-- statement:
--   The Br construction uses the gram P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExistsOnOfPosDef.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExistsOnOfPosDef.lean#L58-L64

import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
open scoped ComplexOrder
variable {D : D7}
variable (D)

theorem Formalism.L2.GlobalTheoryTheory.Br.gramP_eq : gramP D = ((iXm D).map (sigD D : D.host.E →+* D.host.E))ᵀ * gramN D D.R.m le_rfl * iXm D := by sorry
