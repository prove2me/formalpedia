-- Prove2me | Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
-- name    : QEC.QLDPC.mem_chainComplexCSSRowChecks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:20:07.470965+00:00
-- url     : https://prove2.me/theorems/3e359334-b8fb-4435-ab2f-a82dfd29e818
-- title:
--   QLDPC: mem chain Complex CSSRow Checks
-- statement:
--   The QLDPC construction uses the mem chain Complex CSSRow Checks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QLDPC/Core.lean#L273-L281
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QLDPC/Core.lean#L273-L281

import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_ce.hex_31.Def_QEC_Coding_QLDPC_Core
set_option autoImplicit false
open QEC
universe u v w x
open scoped Classical
open QEC.QLDPC

theorem QEC.QLDPC.mem_chainComplexCSSRowChecks
    {ι κ lambda : Type v} [Fintype ι] [Fintype κ] [Fintype lambda]
    (K : Coding.ChainComplexData
      (ZMod 2) (Coding.Word (ZMod 2) κ) (Coding.Word (ZMod 2) ι)
      (Coding.Word (ZMod 2) lambda)) (P : Coding.PauliSymplectic.Binary ι) :
    P ∈ chainComplexCSSRowChecks K ↔
      ∃ c : Sum κ lambda, chainComplexCSSRowCheck K c = P := by sorry
