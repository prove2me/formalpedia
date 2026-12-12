-- Prove2me | Theorems.hex_42.hex_9d.Thm_Formalism_MainNotions_TraceSpectra_valS_sum_ge
-- name    : Formalism.MainNotions.TraceSpectra.valS_sum_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:34.772818+00:00
-- url     : https://prove2.me/theorems/429d14d1-5236-5099-a217-2fc5247892c6
-- title:
--   Trace Spectra: val S sum ge
-- statement:
--   The Trace Spectra construction uses the val S sum ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/ValGen.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/ValGen.lean#L54-L65

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting Formalism.MainNotions.TestSideWords.TwistedFiltration.G1

theorem Formalism.MainNotions.TraceSpectra.valS_sum_ge {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) {α : Type}
    (s : Finset α) (f : α → MvPolynomial (ι × Fin n) R) (a : WithTop ℤ) (h : ∀ i ∈ s, a ≤ valS LL S (f i)) :
    a ≤ valS LL S (∑ i ∈ s, f i) := by sorry
