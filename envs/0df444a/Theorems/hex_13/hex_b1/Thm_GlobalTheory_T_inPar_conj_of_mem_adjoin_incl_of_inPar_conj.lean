-- Prove2me | Theorems.hex_13.hex_b1.Thm_GlobalTheory_T_inPar_conj_of_mem_adjoin_incl_of_inPar_conj
-- name    : GlobalTheory.T.inPar_conj_of_mem_adjoin_incl_of_inPar_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:36.770899+00:00
-- url     : https://prove2.me/theorems/13b11869-f01b-4ec1-9af1-e4c7a7f57147
-- title:
--   T: in Par conj of mem adjoin incl of in Par conj
-- statement:
--   The T construction uses the in Par conj of mem adjoin incl of in Par conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinConjInParStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinConjInParStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInPar
import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInParStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inPar_conj_of_mem_adjoin_incl_of_inPar_conj : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] (a n : ℕ) (γ y₀ : GL (Fin n) F) (δ : GL (Fin n) F'), (δ : Matrix (Fin n) (Fin n) F') ∈ Algebra.adjoin F' {((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F')} → InPar a (y₀⁻¹ * γ * y₀) → InPar a ((incl F F' n y₀)⁻¹ * δ * incl F F' n y₀) := by sorry
