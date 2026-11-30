-- Prove2me | Theorems.hex_20.hex_4e.Thm_GlobalTheory_divAlg_smul_injective
-- name    : GlobalTheory.divAlg_smul_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:30.670829+00:00
-- url     : https://prove2.me/theorems/204e76c2-f43c-4a24-aba1-9a76b9f21d69
-- title:
--   Global Theory: div Alg smul injective
-- statement:
--   The Global Theory construction uses the div Alg smul injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLattice.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLattice.lean#L33-L54

import Mathlib
import Definitions.hex_ff.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionAlgebraOrderNoSmallLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.divAlg_smul_injective {B : Type} [Ring B] [Algebra ℚ B] {O : Type} [Ring O]
    (ι : O →+* B) (hunit : ∀ x : B, x ≠ 0 → IsUnit x) (hinj : Function.Injective ι)
    (hspan : Submodule.span ℚ (Set.range ι) = ⊤)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] (ρ : O →+* Module.End ℤ X)
    (x : X) (hx : x ≠ 0) (a : O) (ha : ρ a x = 0) : a = 0 := by sorry
