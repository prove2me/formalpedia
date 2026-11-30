-- Prove2me | Theorems.hex_1c.hex_67.Thm_GlobalTheory_exists_pow_eq_of_kaehler_D_eq_zero
-- name    : GlobalTheory.exists_pow_eq_of_kaehler_D_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:03:11.883585+00:00
-- url     : https://prove2.me/theorems/1c67b70a-7e1d-4aa2-b28c-797216db2ff7
-- title:
--   Global Theory: exists pow eq of kaehler D eq zero
-- statement:
--   The Global Theory construction uses the exists pow eq of kaehler D eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDEqZero.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDEqZero.lean#L8-L39

import Mathlib
import Definitions.hex_c2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOneStatement
import Definitions.hex_8d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqOneOfPowMemStatement
import Definitions.hex_b9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_pow_eq_of_kaehler_D_eq_zero : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (K : Type) [Field K] [Algebra k K] (f : K), KaehlerDifferential.D k K f = 0 → ∃ h : K, h ^ p = f := by sorry
