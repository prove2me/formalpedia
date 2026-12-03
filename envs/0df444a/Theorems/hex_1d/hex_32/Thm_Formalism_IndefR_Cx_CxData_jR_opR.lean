-- Prove2me | Theorems.hex_1d.hex_32.Thm_Formalism_IndefR_Cx_CxData_jR_opR
-- name    : Formalism.IndefR.Cx.CxData.jR_opR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:17.003191+00:00
-- url     : https://prove2.me/theorems/1d3262f0-5ad1-50df-95b3-a6add3d2ce08
-- title:
--   Cx Data: j R op R
-- statement:
--   The Cx Data construction uses the j R op R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L43-L47

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)

theorem Formalism.IndefR.Cx.CxData.jR_opR (hR : X.KFormR) (t : Bs.Tup) (i : A.OpR t) (x : A.FR t) :
    X.jR t (A.opR t i x) = X.opC t i (X.jR t x) := by sorry
