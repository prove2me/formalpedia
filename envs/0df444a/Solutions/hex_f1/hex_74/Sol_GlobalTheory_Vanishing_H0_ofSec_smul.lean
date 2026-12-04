-- Prove2me | solution 1 for GlobalTheory.Vanishing.H0.ofSec_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:26.769112+00:00
-- url     : https://prove2.me/submissions/e59baf93-e8b4-49d3-84d0-a858a80203b3

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
variable {k k' : Type} [CommRing k] [CommRing k'] {Y T : Scheme.{0}}
open GlobalTheory.Vanishing.H0
variable {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
namespace GlobalTheory.Vanishing.H0
theorem _root_.solution (c : k) (σ : LB.Sec B) : ofSec p O (algX p ⊤ c • σ) = c • ofSec p O σ :=
  sec_ext fun i => fun_ext_ger fun y hy => by
    change germ i y hy.1 hy.2 _ = germ i y hy.1 hy.2 _
    rw [germ_smul, germ_ofSec, germ_ofSec, smul_f, map_mul, ger_resG, ger_algX]
end GlobalTheory.Vanishing.H0
