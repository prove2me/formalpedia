-- Prove2me | Theorems.hex_3b.hex_c5.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFinLen
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFinLen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:06.796828+00:00
-- url     : https://prove2.me/theorems/3bc58584-c1e1-483a-8f19-b732365efbd5
-- title:
--   Annihilator Quotient Finite: ord Fin Len
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Fin Len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L138-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L138-L178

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFinLen :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M], IsFiniteLength R M → ∀ (U : Module.End R M), ∃ (e : Module.End R M) (n : ℕ), (∀ I : Ideal R, IsOrdProj I U e) ∧ ∀ x, (U ^ n) (x - e x) = 0 := by sorry
