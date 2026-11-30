-- Prove2me | Theorems.hex_2e.hex_e2.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_one_left
-- name    : PositivityTheory.Xgf.isogeny_decomposition_product.one_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:16.873456+00:00
-- url     : https://prove2.me/theorems/2ee29f1e-571b-5151-a069-8763a46942d8
-- title:
--   isogeny decomposition product: one left
-- statement:
--   The isogeny decomposition product construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieInt.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieInt.lean#L20-L21

import Definitions.hex_8f.hex_68.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntC
import Definitions.hex_f2.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalenceStatement
import Definitions.hex_52.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmoothStatement
import Definitions.hex_70.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualFamilyIsBasisStatement
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_78.hex_88.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieInt
import Theorems.hex_53.hex_4f.Thm_CoverDenseAlt_one_left
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_ChartDer_one_left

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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product

theorem PositivityTheory.Xgf.isogeny_decomposition_product.one_left {S : Scheme.{0}} {X A : Over S} [GrpObj A] : (1 : X ⟶ A).left = X.hom ≫ η[A].left := by sorry
