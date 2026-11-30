-- Prove2me | Theorems.hex_0d.hex_d6.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_C2__19c205b9728f
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_C2__19c205b9728f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:00.697799+00:00
-- url     : https://prove2.me/theorems/0dd6530e-5ebc-4f3a-b1e2-710a104dd756
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series C2  19c205b9728f: P2 M Formalism Main Notions N Frobenius Power Series C2  19c205b9728f
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series C2  19c205b9728f construction uses the P2 M Formalism Main Notions N Frobenius Power Series C2  19c205b9728f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairOfMemSingle.lean#L137-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairOfMemSingle.lean#L137-L151

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_C2__19c205b9728f {g : O⟦X⟧} (hg : IsDist g) (f : O⟦X⟧) (k : ℕ) :
    (∃ (a : O⟦X⟧) (n : ℕ), C ϖ ^ n * (f - C ϖ ^ k * a) ∈ Ideal.span {g}) ↔
      f ∈ Ideal.span {C ϖ ^ k, g} := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«C2'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_C2__19c205b9728f
