-- Prove2me | Theorems.hex_41.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_shift_cf
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.shift_cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:00:33.618301+00:00
-- url     : https://prove2.me/theorems/41174792-7ffe-5be3-a3e9-173f1005a4e3
-- title:
--   Weier D: shift cf
-- statement:
--   The Weier D construction uses the shift cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffEqZeroOfSumEqZero.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffEqZeroOfSumEqZero.lean#L124-L127

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧} (hg : g.map (IsLocalRing.residue O) ≠ 0)
include hg
omit hg

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.shift_cf (f : O⟦X⟧) (i : ℕ) :
    (mk fun p => coeff (p + 1) (cf g f i)) = cf g (f /ʷ g) i := by sorry
