-- Prove2me | Theorems.hex_01.hex_32.Thm_Formalism_L2_DIV_Cons_sgRec_eq_sgFl
-- name    : Formalism.L2.DIV.Cons.sgRec_eq_sgFl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:15:18.987915+00:00
-- url     : https://prove2.me/theorems/01322f22-5ed8-5fdb-a870-ce6e27525dde
-- title:
--   Cons: sg Rec eq sg Fl
-- statement:
--   The Cons construction uses the sg Rec eq sg Fl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/ShiftOfColTie.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/ShiftOfColTie.lean#L12-L12

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
variable {D : D7}

theorem Formalism.L2.DIV.Cons.sgRec_eq_sgFl (L : SizeData₂ D) (u : D.what₂.Word) : sgRec L u = Formalism.L2.G.ServJoint.sgFl L u := by sorry
