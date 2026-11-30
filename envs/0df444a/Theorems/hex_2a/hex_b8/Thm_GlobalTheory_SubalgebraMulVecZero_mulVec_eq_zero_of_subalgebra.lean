-- Prove2me | Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SubalgebraMulVecZero_mulVec_eq_zero_of_subalgebra
-- name    : GlobalTheory.SubalgebraMulVecZero.mulVec_eq_zero_of_subalgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:11.785006+00:00
-- url     : https://prove2.me/theorems/2ab89405-8b14-4fd8-a418-b7e4c2d1b42f
-- title:
--   Subalgebra Mul Vec Zero: mul Vec eq zero of subalgebra
-- statement:
--   The Subalgebra Mul Vec Zero construction uses the mul Vec eq zero of subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L43-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L43-L90

import Mathlib
import Definitions.hex_34.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqZeroOfSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubalgebraMulVecZero

theorem GlobalTheory.SubalgebraMulVecZero.mulVec_eq_zero_of_subalgebra {O S : Type} [CommRing O] [CommRing S] [IsDomain S]
    [Algebra O S] (B : Subalgebra O S) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix κ ι S) (hM : ∀ (i : κ) (j : ι), M i j ∈ B)
    (hinj : ∀ v : ι → S, (∀ j, v j ∈ B) → Matrix.mulVec M v = 0 → v = 0)
    (w : ι → S) (hw : Matrix.mulVec M w = 0) : w = 0 := by sorry
