-- Prove2me | Theorems.hex_3c.hex_46.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_toR_tan
-- name    : PositivityTheory.Xgf.isogeny_decomposition_product.toR_tan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:23.405127+00:00
-- url     : https://prove2.me/theorems/3c46f7f5-291c-5dd1-a9e7-1e8b1ffebcae
-- title:
--   isogeny decomposition product: to R tan
-- statement:
--   The isogeny decomposition product construction uses the to R tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L19-L25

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

theorem PositivityTheory.Xgf.isogeny_decomposition_product.toR_tan {A : Over (Sp R)} [GrpObj A] (t : epsAt (𝟙 (Sp R)) ⟶ A) (ht : IsTanAt A (𝟙 (Sp R)) t) :
    IsTangent (toR t) := by sorry
