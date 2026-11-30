-- Prove2me | Theorems.hex_2c.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_prod
-- name    : Formalism.L2.FormalSeriesBounds.VP.IntS_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:03:36.76117+00:00
-- url     : https://prove2.me/theorems/2ceac6b7-8386-538e-b980-8b8754113df7
-- title:
--   VP: Int S prod
-- statement:
--   The VP construction uses the Int S prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IntSProd.lean#L51-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IntSProd.lean#L51-L77

import Definitions.hex_9e.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffSinglePointZero
import Definitions.hex_12.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_IntSProd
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] {V : VF C} {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.VP.IntS_prod {ι : Type} (s : Finset ι) {F : ι → MvPowerSeries σ C} (h : ∀ i ∈ s, IntS V (F i)) :
    IntS V (∏ i ∈ s, F i) := by sorry
