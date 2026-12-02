-- Prove2me | Theorems.hex_0a.hex_c9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_B__nonneg_dc52d494f469
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_B__nonneg_dc52d494f469
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:16:34.164483+00:00
-- url     : https://prove2.me/theorems/0ac9f525-5268-4d2f-be02-ec077d596413
-- title:
--   P2 M Reciprocity Theory Chart Restriction G FD Fractional Slice Domains B  nonneg dc52d494f469: P2 M Reciprocity Theory Chart Restriction G FD Fractional Slice Domains B  nonneg dc52d494f469
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G FD Fractional Slice Domains B  nonneg dc52d494f469 construction uses the P2 M Reciprocity Theory Chart Restriction G FD Fractional Slice Domains B  nonneg dc52d494f469 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L154-L156

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))

theorem P2M_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_B__nonneg_dc52d494f469 : 0 ≤ Bω X ω := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«FD».«FractionalSliceDomains».«Bω_nonneg» := P2M_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_B__nonneg_dc52d494f469
