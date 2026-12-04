-- Prove2me | solution 1 for GlobalTheory.SecTensor.isLocalizedModule_chartLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:30:49.513542+00:00
-- url     : https://prove2.me/submissions/3c61f1a8-37d2-4ec5-b5be-feaae18a02fd

import Mathlib
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_63.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyTensorLineBundleGlobalSectionsEquiv
import Theorems.hex_4c.hex_cc.Thm_GlobalTheory_AbLaw_SecOn_isLocalizedModule_resBasicOpen
import Theorems.hex_b7.hex_13.Thm_GlobalTheory_AbLaw_SecOn_restrict_eq_map
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_LB_chartEquiv_apply
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.SecTensor
open TensorProduct GlobalTheory.LB
variable {T : Scheme.{0}}
namespace GlobalTheory.SecTensor
theorem _root_.solution [IsAffine T] (L : LB T) (hL : L.IsLB) (r : Γ(T, ⊤)) (i : L.ι)
    (h : T.basicOpen r ≤ L.U i) : IsLocalizedModule.Away r (chartLoc L r i h) := by
  haveI := AbLaw.SecOn.isLocalizedModule_resBasicOpen hL (isAffineOpen_top T) r
  haveI := IsLocalizedModule.of_linearEquiv (S := .powers r) (f := AbLaw.SecOn.resBasicOpen L r)
    (chartEquivTop L hL r i h)
  haveI := IsLocalizedModule.of_linearEquiv_right (S := .powers r)
    (f := (chartEquivTop L hL r i h).toLinearMap ∘ₗ AbLaw.SecOn.resBasicOpen L r)
    (globalEquiv L).symm
  have e : chartLoc L r i h = ((chartEquivTop L hL r i h).toLinearMap ∘ₗ
      AbLaw.SecOn.resBasicOpen L r) ∘ₗ (globalEquiv L).symm.toLinearMap := by
    ext s
    change resG T h (s.f i) = chartEquiv hL i h (AbLaw.SecOn.restrict L _ (ofSec s ⊤))
    rw [chartEquiv_apply, AbLaw.SecOn.restrict_eq_map, coord_map, coord_ofSec, resG_resG, resG_resG]
  rw [e]
  infer_instance
end GlobalTheory.SecTensor
