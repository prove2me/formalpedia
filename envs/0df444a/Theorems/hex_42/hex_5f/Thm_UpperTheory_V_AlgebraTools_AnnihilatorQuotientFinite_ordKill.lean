-- Prove2me | Theorems.hex_42.hex_5f.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordKill
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordKill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:53.9473+00:00
-- url     : https://prove2.me/theorems/425fcae2-8838-5d87-824d-0c44dace7bc2
-- title:
--   Annihilator Quotient Finite: ord Kill
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L365-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L365-L375

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordKill :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}, OrdAdm M I → OrdAdm N I → ∀ {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : ∀ x, f (U x) = V (f x)), Function.Surjective f → ∀ r : ℕ, (∀ x, f x = 0 → (U ^ r) x = 0) → Function.Bijective (ordMap (A' := R) f hf) := by sorry
