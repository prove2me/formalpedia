-- Prove2me | Theorems.hex_44.hex_8d.Thm_GlobalTheory_MoritaLocal_smul_eq_zero_of_equiv
-- name    : GlobalTheory.MoritaLocal.smul_eq_zero_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:06.016534+00:00
-- url     : https://prove2.me/theorems/448dbc98-90fe-5afc-bc25-ef017ccce99c
-- title:
--   Morita Local: smul eq zero of equiv
-- statement:
--   The Morita Local construction uses the smul eq zero of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoritaNonemptyEquivOfLocalQuotientMatrix.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoritaNonemptyEquivOfLocalQuotientMatrix.lean#L8-L13

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
import Definitions.hex_43.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaNonemptyEquivOfLocalQuotientMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MoritaLocal
open GlobalTheory.Morita

theorem GlobalTheory.MoritaLocal.smul_eq_zero_of_equiv {R : Type} [CommRing R] (I : Ideal R) {M : Type} [AddCommGroup M] [Module R M]
    {n : ℕ} (e : M ≃ₗ[R] (Fin n → R ⧸ I)) {c : R} (hc : c ∈ I) (x : M) : c • x = 0 := by sorry
