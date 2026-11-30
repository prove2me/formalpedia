-- Prove2me | Theorems.hex_2e.hex_d4.Thm_GlobalTheory_fromSpec_prime_comap_bot_lies_over_genericPoint
-- name    : GlobalTheory.fromSpec_prime_comap_bot_lies_over_genericPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:54.572396+00:00
-- url     : https://prove2.me/theorems/2ed4559d-e142-4c21-99e5-2a5afe7f2076
-- title:
--   Global Theory: from Spec prime comap bot lies over generic Point
-- statement:
--   The Global Theory construction uses the from Spec prime comap bot lies over generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromSpecComapEqBotEqGenericPoint.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromSpecComapEqBotEqGenericPoint.lean#L7-L25

import Mathlib
import Definitions.hex_44.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecComapEqBotEqGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.fromSpec_prime_comap_bot_lies_over_genericPoint :
    ∀ (X Y : Scheme.{0}) [IsIntegral X] (π : Y ⟶ X) (V : X.Opens), IsAffineOpen V →
      ∀ (hW : IsAffineOpen (π ⁻¹ᵁ V)) (P : Ideal Γ(Y, π ⁻¹ᵁ V)) (hP : P.IsPrime),
        P.comap (π.app V).hom = ⊥ → π (hW.fromSpec ⟨P, hP⟩) = genericPoint X := by sorry
