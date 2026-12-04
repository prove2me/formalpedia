-- Prove2me | Theorems.hex_1c.hex_7b.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_span_mul
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.span_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:40:58.775129+00:00
-- url     : https://prove2.me/theorems/1c7b0bd3-dc2c-5ebd-a2e9-8ca642737ca3
-- title:
--   Coef Poly Pf: span mul
-- statement:
--   The Coef Poly Pf construction uses the span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L43-L47

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.span_mul {Φ Ψ : Mat n → KG ε → ℂ} (hΦ : Φ ∈ Submodule.span ℂ (Gen (ε := ε)))
    (hΨ : Ψ ∈ Submodule.span ℂ (Gen (ε := ε))) : Φ * Ψ ∈ Submodule.span ℂ (Gen (ε := ε)) := by sorry
