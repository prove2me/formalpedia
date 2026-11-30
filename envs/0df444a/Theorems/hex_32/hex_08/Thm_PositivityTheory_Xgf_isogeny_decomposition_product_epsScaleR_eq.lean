-- Prove2me | Theorems.hex_32.hex_08.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_epsScaleR_eq
-- name    : PositivityTheory.Xgf.isogeny_decomposition_product.epsScaleR_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:21.80684+00:00
-- url     : https://prove2.me/theorems/3208a4cc-c06b-5798-8f7f-3bf78675373f
-- title:
--   isogeny decomposition product: eps Scale R eq
-- statement:
--   The isogeny decomposition product construction uses the eps Scale R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L27-L27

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

theorem PositivityTheory.Xgf.isogeny_decomposition_product.epsScaleR_eq (c : R) : epsScaleR c = GlobalTheory.CompanionTheory.Ar.epsMul c := by sorry
