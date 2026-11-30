-- Prove2me | Theorems.hex_3f.hex_51.Thm_P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a
-- name    : P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:33.141914+00:00
-- url     : https://prove2.me/theorems/3f516352-a676-49c9-8471-94f90c2bdd7a
-- title:
--   P2 M Global Theory T exists pow eq of kaehler D eq zero  d08046a5810a: P2 M Global Theory T exists pow eq of kaehler D eq zero  d08046a5810a
-- statement:
--   The P2 M Global Theory T exists pow eq of kaehler D eq zero  d08046a5810a construction uses the P2 M Global Theory T exists pow eq of kaehler D eq zero  d08046a5810a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDEqZeroStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDEqZeroStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZero
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (K : Type) [Field K] [Algebra k K] (f : K), KaehlerDifferential.D k K f = 0 → ∃ h : K, h ^ p = f := by sorry

alias «GlobalTheory».«T».«exists_pow_eq_of_kaehler_D_eq_zero'» := P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a
