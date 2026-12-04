-- Prove2me | Theorems.hex_36.hex_46.Thm_Formalism_L2_Col_GSDBC_Lifts_eq_zero
-- name    : Formalism.L2.Col.GSDBC.Lifts.eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:53.029604+00:00
-- url     : https://prove2.me/theorems/364613c9-cce9-51e9-a423-56cc89eb3f03
-- title:
--   Lifts: eq zero
-- statement:
--   The Lifts construction uses the eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L114-L119

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
variable (b)

theorem Formalism.L2.Col.GSDBC.Lifts.eq_zero (F : CoefFrame ι) {A' : Module.End L S'.EqFun} (hA : b.Lifts A' 0) : A' = 0 := by sorry
