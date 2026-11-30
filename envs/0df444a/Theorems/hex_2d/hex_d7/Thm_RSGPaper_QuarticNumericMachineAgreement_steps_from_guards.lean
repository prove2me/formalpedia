-- Prove2me | Theorems.hex_2d.hex_d7.Thm_RSGPaper_QuarticNumericMachineAgreement_steps_from_guards
-- name    : RSGPaper.QuarticNumericMachineAgreement.steps_from_guards
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:59:44.864162+00:00
-- url     : https://prove2.me/theorems/2dd7346b-d99b-551f-8209-d9b2b502e93d
-- title:
--   Step-schedule agreement for padded SAT inputs
-- statement:
--   If the guard tables agree for every padded 3-SAT input, the executable compiler's ordered schedule satisfies the typed step agreement required by its output-correctness proof.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericMachineAgreement.steps_from_guards :
(∀ (φ : RSGRecognition.Formula),
    RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement (RSGPaper.QuarticNumericMachineAgreement.rawFuel φ)
      (RSGPaper.QuarticSATWidth.side φ) (RSGPaper.QuarticNumericMachineAgreement.raw φ)) →
  RSGPaper.QuarticNumericCompileExact.StepAgreement := by sorry
