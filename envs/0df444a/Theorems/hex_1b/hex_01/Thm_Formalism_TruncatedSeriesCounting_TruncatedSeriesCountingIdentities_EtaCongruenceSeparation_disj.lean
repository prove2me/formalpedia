-- Prove2me | Theorems.hex_1b.hex_01.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_EtaCongruenceSeparation_disj
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation.disj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:37:41.034853+00:00
-- url     : https://prove2.me/theorems/1b01f452-a93c-5d43-adb7-6145d4157342
-- title:
--   Eta Congruence Separation: disj
-- statement:
--   The Eta Congruence Separation construction uses the disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/PropEta.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/PropEta.lean#L63-L81

import Definitions.hex_57.hex_79.Def_Formalism_TruncatedSeriesCounting_LemmaDetPoly
import Definitions.hex_8d.hex_c8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthQuotSmulRangeFree
import Definitions.hex_a1.hex_31.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_PropEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG Formalism.NG.QuotientPowerLengths Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Module IsDiscreteValuationRing
noncomputable section
universe u v w
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type*} [Finite X]
  {T : Subalgebra O (X → O)} {V : Type*} [AddCommGroup V] [Module (FractionRing O) V]
  [Module O V] [IsScalarTower O (FractionRing O) V] [FiniteDimensional (FractionRing O) V]
  {act : T →+* Module.End (FractionRing O) V}

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation.disj (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) (S : Set X) :
    Disjoint (VS T act S) (VS T act Sᶜ) := by sorry
