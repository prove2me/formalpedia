-- Prove2me | Theorems.hex_44.hex_1e.Thm_PositivityTheory_Xgp_c_bm_exists_local_exists_goodDomain
-- name    : PositivityTheory.Xgp.c_bm_exists_local.exists_goodDomain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:06:24.216127+00:00
-- url     : https://prove2.me/theorems/441e29da-b0d7-5794-8f8f-782b8a073e08
-- title:
--   c bm exists local: exists good Domain
-- statement:
--   The c bm exists local construction uses the exists good Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/InBlockChartOfInChart.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/InBlockChartOfInChart.lean#L88-L112

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Q₀ : Ideal (MRing J)}

theorem PositivityTheory.Xgp.c_bm_exists_local.exists_goodDomain {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
    {y : (Σ k, ι k) → Φ} {Ψ : Type} [Finite Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
    (F : FrameData ι Ψ N M.Ω M.blk) {Z : Scheme.{0}} {ξ : Spec (CommRingCat.of M.Ω) ⟶ Z}
    (tie : CoordTie ℤ ξ fun c' : (k : NonPluckerBlocks M.blk) → baseIdx ι M.blk k => ∏ k, M.x ⟨k, c' k⟩)
    {z : Spec (CommRingCat.of ℂ) ⟶ Z} {w : (Σ k, baseIdx ι M.blk k) → ℂ} (hz : genPt ξ ⤳ centre z)
    (hw : CoordsAt ξ M.x z w) (hF : M.GoodAt F (mCoordIdeal w)) :
    ∃ f : M.Ω, InFrameDomain M.x F.c f w ∧
      ∀ p : Cpt ξ, InChart ξ (segreCoord M.x) F.c p → unitAt ξ p f → M.GoodAt F (ptIdeal ξ M.x p) := by sorry
