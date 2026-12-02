-- Prove2me | Theorems.hex_2f.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_mem_admissibleImaginary_iff
-- name    : ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.mem_admissibleImaginary_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:11.948662+00:00
-- url     : https://prove2.me/theorems/2f345c88-0b12-5c80-81e3-eec17bd5ebc2
-- title:
--   Fractional Slice Domains: mem admissible Imaginary iff
-- statement:
--   The Fractional Slice Domains construction uses the mem admissible Imaginary iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L44-L65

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

theorem ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.mem_admissibleImaginary_iff (hx : x ∈ X.dom) (hξ : X.IsIso ξ) (y : X.Ψ → ℝ) :
    y ∈ AdmissibleHermitianColumns.admissibleImaginary X ξ x ↔ ∀ τ, 0 < 1 + X.c τ * y τ * X.maj x τ (Data.emb τ.1 ξ) := by sorry
