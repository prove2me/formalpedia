-- Prove2me | Theorems.hex_0e.hex_d7.Thm_GlobalTheory_FinGL_LeviWh_eq_one_off_mul
-- name    : GlobalTheory.FinGL.LeviWh.eq_one_off_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:25:59.640875+00:00
-- url     : https://prove2.me/theorems/0ed74b01-edc5-588d-ab65-bbac50c15c9e
-- title:
--   Levi Wh: eq one off mul
-- statement:
--   The Levi Wh construction uses the eq one off mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockTriVecMulEqSinglePred.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockTriVecMulEqSinglePred.lean#L10-L24

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_e5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module Matrix

theorem GlobalTheory.FinGL.LeviWh.eq_one_off_mul {F : Type} [Field F] {r : ℕ} (S : Fin r → Prop) (M N : Matrix (Fin r) (Fin r) F)
    (hM : ∀ i j, ¬ (S i ∧ S j) → M i j = (1 : Matrix (Fin r) (Fin r) F) i j)
    (hN : ∀ i j, ¬ (S i ∧ S j) → N i j = (1 : Matrix (Fin r) (Fin r) F) i j) :
    ∀ i j, ¬ (S i ∧ S j) → (M * N) i j = (1 : Matrix (Fin r) (Fin r) F) i j := by sorry
