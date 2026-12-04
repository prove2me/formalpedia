-- Prove2me | Theorems.hex_1b.hex_9e.Thm_Formalism_IndefR_Cx_CxData_lin_uQ_injective
-- name    : Formalism.IndefR.Cx.CxData.lin_uQ_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:19.968146+00:00
-- url     : https://prove2.me/theorems/1b9eede4-b737-5120-83f3-822221ed2cf4
-- title:
--   Cx Data: lin u Q injective
-- statement:
--   The Cx Data construction uses the lin u Q injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfMemRangeAdjoint.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfMemRangeAdjoint.lean#L53-L57

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)

theorem Formalism.IndefR.Cx.CxData.lin_uQ_injective (hW : (lv (fc X.zs) b).WF) (hn : 0 < X.nP b) (hIso : X.IsoR cr b) (t : Bs.Tup) :
    Function.Injective (lin (X.uQ cr b t)) := by sorry
