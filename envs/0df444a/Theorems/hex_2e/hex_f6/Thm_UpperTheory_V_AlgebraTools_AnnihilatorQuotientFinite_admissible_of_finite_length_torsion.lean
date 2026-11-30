-- Prove2me | Theorems.hex_2e.hex_f6.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_admissible_of_finite_length_torsion
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.admissible_of_finite_length_torsion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:52.465781+00:00
-- url     : https://prove2.me/theorems/2ef611a1-dcdd-48b0-8f79-0f4df5c13e4f
-- title:
--   Annihilator Quotient Finite: admissible of finite length torsion
-- statement:
--   The Annihilator Quotient Finite construction uses the admissible of finite length torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L297-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L297-L310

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.admissible_of_finite_length_torsion :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (I : Ideal R) (r : ℕ), IsFiniteLength R M → (I ^ r • ⊤ : Submodule R M) = ⊥ → OrdAdm M I := by sorry
