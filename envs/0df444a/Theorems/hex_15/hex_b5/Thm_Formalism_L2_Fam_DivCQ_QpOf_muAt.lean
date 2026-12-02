-- Prove2me | Theorems.hex_15.hex_b5.Thm_Formalism_L2_Fam_DivCQ_QpOf_muAt
-- name    : Formalism.L2.Fam.DivCQ.QpOf_muAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:30:28.173461+00:00
-- url     : https://prove2.me/theorems/15b5eaa3-256f-5880-b04a-c138d58cde53
-- title:
--   Div CQ: Qp Of mu At
-- statement:
--   The Div CQ construction uses the Qp Of mu At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L79-L89

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.QpOf_muAt (Tp : TupTied D C nch) (hf : XiRamFin Tp) (w : D.what₂.places.Pl) :
    D.what₂.places.resChar w ∉ QpOf Tp hf (D.what₂.muAt w) := by sorry
