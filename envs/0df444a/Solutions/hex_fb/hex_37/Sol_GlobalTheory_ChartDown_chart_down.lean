-- Prove2me | solution 1 for GlobalTheory.ChartDown.chart_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:24:35.748626+00:00
-- url     : https://prove2.me/submissions/56a70c61-949c-4acf-8418-38ca13f17a8c

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainPreimageStatement
import Definitions.hex_3a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsOnOpenPullStatement
import Definitions.hex_82.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDualNumberPointsFrameStatement
import Definitions.hex_de.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionPreimage
import Theorems.hex_42.hex_14.Thm_GlobalTheory_T_exists_affine_domain_preimage
import Theorems.hex_32.hex_cf.Thm_GlobalTheory_T_exists_dual_number_points_frame
import Theorems.hex_49.hex_e4.Thm_GlobalTheory_T_exists_sections_on_open_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
open GlobalTheory GlobalTheory.ChartDown
namespace GlobalTheory.ChartDown
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), IsOpenImmersion v → Nonempty (SABMap Y'.t Y.t v) → ∀ (M : MChart Y) (y : Y'.X), v y ∈ M.U → ∃ M' : MChart Y', y ∈ M'.U := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' v hv ⟨n⟩ M y hy
  obtain ⟨U', hU', hd, hyU, hle⟩ := GlobalTheory.T.exists_affine_domain_preimage v hv M.U M.hU M.dom y hy
  obtain ⟨θ, hθ, hne⟩ := GlobalTheory.T.exists_sections_on_open_pull Y Y' v n M U' hle
  obtain ⟨k, v₀, ρ, hl⟩ := GlobalTheory.T.exists_dual_number_points_frame Y Y' v n M U' hU' hle
  exact ⟨⟨U', hU', hd, θ, hθ, hne, k, v₀, ρ, hl⟩, hyU⟩
end GlobalTheory.ChartDown
