-- Prove2me | Theorems.hex_2c.hex_53.Thm_GlobalTheory_PhiUpperDeriv_differentiableAt_leadMinor
-- name    : GlobalTheory.PhiUpperDeriv.differentiableAt_leadMinor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:14:59.310027+00:00
-- url     : https://prove2.me/theorems/2c533bb8-5c86-56cd-951b-4b7fb480b25e
-- title:
--   Phi Upper Deriv: differentiable At lead Minor
-- statement:
--   The Phi Upper Deriv construction uses the differentiable At lead Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivLeadingMinorPowerProductStrictUpperEqZero.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivLeadingMinorPowerProductStrictUpperEqZero.lean#L22-L42

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivLeadingMinorPowerProductStrictUpperEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.PhiUpperDeriv

theorem GlobalTheory.PhiUpperDeriv.differentiableAt_leadMinor {n : ℕ} (l : ℕ) (hl : l ≤ n) (z : Matrix (Fin n) (Fin n) ℂ) :
    DifferentiableAt ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => leadMinor y l hl) z := by sorry
