-- Prove2me | Theorems.hex_3d.hex_b4.Thm_GlobalTheory_FrameUnif_Tests_pow_four_complementary_modEight
-- name    : GlobalTheory.FrameUnif.Tests.pow_four_complementary_modEight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:00.27787+00:00
-- url     : https://prove2.me/theorems/3db42755-d03a-5652-9fd5-0581beee0577
-- title:
--   Tests: pow four complementary mod Eight
-- statement:
--   The Tests construction uses the pow four complementary mod Eight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L50-L65

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.FrameUnif.Tests.pow_four_complementary_modEight (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) :
    (∃ v : 𝓞 E, H.w0 ^ 4 + (1 - H.w0) ^ 4 = 1 + 8 * v) ∧ ∃ v : 𝓞 E, H.w0 ^ 4 * (1 - H.w0) ^ 4 = 8 * v := by sorry
