-- Prove2me | Theorems.hex_29.hex_11.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_cancel
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.cancel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:10.766126+00:00
-- url     : https://prove2.me/theorems/291198ac-fa55-571e-ac7c-d773295efea4
-- title:
--   Arc Length Three Descent: cancel
-- statement:
--   The Arc Length Three Descent construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L21-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L21-L61

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.cancel {ϖ : O} (hϖ : Irreducible ϖ) {G : O⟦X⟧} (hG : IsDist G) (a m : ℕ) {H : O⟦X⟧}
    (h : C ϖ ^ a * H ∈ Ideal.span {C ϖ ^ (a + m), G}) : H ∈ Ideal.span {C ϖ ^ m, G} := by sorry
