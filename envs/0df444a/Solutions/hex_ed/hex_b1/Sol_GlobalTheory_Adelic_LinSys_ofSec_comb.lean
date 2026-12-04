-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.ofSec_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:16.779683+00:00
-- url     : https://prove2.me/submissions/4ae5c2ae-2d7f-4e81-beaa-4977645be592

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_f1.hex_74.Thm_GlobalTheory_Vanishing_H0_ofSec_smul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
open GlobalTheory GlobalTheory.Adelic
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.Adelic
namespace LinSys
theorem _root_.solution {k : Type} [Field k] (S : LinSys k) (O : S.Y.Opens) (u : Fin S.N → k) :
    H0.ofSec S.str O (S.comb u) = ∑ j, u j • H0.ofSec S.str O (S.b j) := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => Eq.trans
    (congrArg (fun a => H0.ofSec S.str O (a • S.b j)) (?_ : _ = algX S.str ⊤ (u j))) (H0.ofSec_smul _ _))
  change S.str.appTop _ = _
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
end LinSys
end GlobalTheory.Adelic
