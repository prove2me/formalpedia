-- Prove2me | solution 2 for PositivityTheory.Xgf.isogeny_decomposition_product.toR_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:36:57.725076+00:00
-- url     : https://prove2.me/submissions/0f8fbfdd-4e4f-4f52-8a31-b81a5499eac6

import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_1a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product
variable {R : Type} [CommRing R]
theorem solution {A : Over (Sp R)} (t : epsAt (𝟙 (Sp R)) ⟶ A) : (toR t).left = t.left := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
