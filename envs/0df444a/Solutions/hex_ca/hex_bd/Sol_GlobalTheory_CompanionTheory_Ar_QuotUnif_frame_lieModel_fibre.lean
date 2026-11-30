-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.QuotUnif.frame_lieModel_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:22.633547+00:00
-- url     : https://prove2.me/submissions/95060f9f-d6ff-4ed6-be9a-abb544095f9e

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_71.hex_85.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationModel
import Definitions.hex_f3.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExists
import Theorems.hex_1c.hex_f7.Thm_PositivityTheory_Xgn_quotient_uniformization_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif
namespace GlobalTheory.CompanionTheory.Ar.QuotUnif
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (n a : ℕ) (C : Flat.BdryChart Xo σ n a) (u : Fin n → ℂ), ∃ Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ), ∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i)) :=
  @PositivityTheory.Xgn.quotient_uniformization_model
end GlobalTheory.CompanionTheory.Ar.QuotUnif
