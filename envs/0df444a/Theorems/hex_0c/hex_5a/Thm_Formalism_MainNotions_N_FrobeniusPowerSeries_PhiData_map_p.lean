-- Prove2me | Theorems.hex_0c.hex_5a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_map_p
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.map_p
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:16.413142+00:00
-- url     : https://prove2.me/theorems/0c5acf5c-0330-4bd9-b5dc-c5cdd6b84764
-- title:
--   Phi Data: map p
-- statement:
--   The Phi Data construction uses the map p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L70-L89

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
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
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.map_p (s : ℕ) : ∃ w : (IsLocalRing.ResidueField O)⟦X⟧, IsUnit w ∧
    (P.p s).map (IsLocalRing.residue O) = w * X ^ (l ^ s) := by sorry
