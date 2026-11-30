-- Prove2me | Theorems.hex_35.hex_b4.Thm_GlobalTheory_CasimirOrder_det_smul_eq_sum
-- name    : GlobalTheory.CasimirOrder.det_smul_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:32.027105+00:00
-- url     : https://prove2.me/theorems/35b40f4d-e4c0-5d30-b225-974398f67f01
-- title:
--   Casimir Order: det smul eq sum
-- statement:
--   The Casimir Order construction uses the det smul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjugateGramSymm.lean#L27-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjugateGramSymm.lean#L27-L58

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]
variable {r : ℕ}

theorem GlobalTheory.CasimirOrder.det_smul_eq_sum (x : Module.Basis (Fin r) ℤ O) (b : LinearMap.BilinForm ℤ O)
    (hb : ∀ u v, b u v = b v u) (v : O) :
    (Matrix.of fun i j => b (x i) (x j)).det • v =
      ∑ i, ∑ j, ((Matrix.of fun i j => b (x i) (x j)).adjugate i j * b (x i) v) • x j := by sorry
