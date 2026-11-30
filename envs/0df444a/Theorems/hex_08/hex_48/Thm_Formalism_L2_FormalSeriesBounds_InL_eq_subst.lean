-- Prove2me | Theorems.hex_08.hex_48.Thm_Formalism_L2_FormalSeriesBounds_InL_eq_subst
-- name    : Formalism.L2.FormalSeriesBounds.InL.eq_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:24:21.05742+00:00
-- url     : https://prove2.me/theorems/0848f936-ba07-4e12-bddd-17bed1019257
-- title:
--   In L: eq subst
-- statement:
--   The In L construction uses the eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GeOfPowEqOne.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GeOfPowEqOne.lean#L23-L29

import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_d3.hex_1d.Def_Formalism_LocalToGlobal_CharacterGerms_GeOfPowEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.InL.eq_subst {l : ℕ} (hl : 0 < l) {f : PowerSeries C} (hf : InL l f) :
    f = PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ l) (dnL l f) := by sorry
