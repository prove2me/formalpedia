-- Prove2me | solution 1 for GlobalTheory.ArcLie.lf_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:34.741535+00:00
-- url     : https://prove2.me/submissions/21459cc0-b59a-4d3a-a68f-8ae91bb74086

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_ArcLie_ptF_snd
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd
import Theorems.hex_60.hex_59.Thm_GlobalTheory_ArcLie_eq_lf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
variable {S : Type} [CommRing S] [Algebra c.F S]
namespace GlobalTheory.ArcLie
theorem _root_.solution {y y' : FrPt Xo c S} (h : y'.x = y.x) (w) (hw : IsTanAt y.x w) (hw' : IsTanAt y'.x w) :
    lf Y y' w hw' = lf Y y w hw :=
  eq_lf Y y w hw _ (lf_fst Y _ _ _) (by rw [← Category.assoc, lf_snd, Category.assoc, ptF_snd])
end GlobalTheory.ArcLie
