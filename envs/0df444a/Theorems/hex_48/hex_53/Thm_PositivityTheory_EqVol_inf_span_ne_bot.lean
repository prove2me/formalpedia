-- Prove2me | Theorems.hex_48.hex_53.Thm_PositivityTheory_EqVol_inf_span_ne_bot
-- name    : PositivityTheory.EqVol.inf_span_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:32:35.896103+00:00
-- url     : https://prove2.me/theorems/4853c821-e8be-558e-b1fd-9187d9338e41
-- title:
--   Eq Vol: inf span ne bot
-- statement:
--   The Eq Vol construction uses the inf span ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InfSpanNeBot.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InfSpanNeBot.lean#L57-L64

import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_ef.hex_1c.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.PjFree

theorem PositivityTheory.EqVol.inf_span_ne_bot {R : Type} [CommRing R] [IsDomain R] {I J : Ideal R} {m a : R} (h : I * J = Ideal.span {m})
    (hm : m ≠ 0) (ha : a ≠ 0) : I ⊓ Ideal.span {a} ≠ ⊥ := by sorry
