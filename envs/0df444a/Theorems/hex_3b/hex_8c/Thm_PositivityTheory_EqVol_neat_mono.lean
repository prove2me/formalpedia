-- Prove2me | Theorems.hex_3b.hex_8c.Thm_PositivityTheory_EqVol_neat_mono
-- name    : PositivityTheory.EqVol.neat_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:57.177509+00:00
-- url     : https://prove2.me/theorems/3b8ccfa7-327e-5b81-b2a5-562313e84454
-- title:
--   Eq Vol: neat mono
-- statement:
--   The Eq Vol construction uses the neat mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LevelIdeal.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LevelIdeal.lean#L34-L35

import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_EqVolSDOf
import Definitions.hex_ef.hex_1c.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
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
open Matrix NumberField IsDedekindDomain MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
  ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates

theorem PositivityTheory.EqVol.neat_mono {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {c : E ≃ₐ[F] E}
    {𝔞 𝔟 : Ideal (𝓞 E)} (h : 𝔞 ≤ 𝔟) (hb : Neat c 𝔟) : Neat c 𝔞 := by sorry
