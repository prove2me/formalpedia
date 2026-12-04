-- Prove2me | Theorems.hex_05.hex_83.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_gen_mul
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.gen_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:45:56.691622+00:00
-- url     : https://prove2.me/theorems/058333ab-b450-5644-b718-3d76c835413d
-- title:
--   Coef Poly Pf: gen mul
-- statement:
--   The Coef Poly Pf construction uses the gen mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L35-L41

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.gen_mul : (Gen : Set (Mat n → KG ε → ℂ)) * (Gen : Set (Mat n → KG ε → ℂ)) ⊆ Gen := by sorry
