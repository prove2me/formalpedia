-- Prove2me | solution 1 for GlobalTheory.Vert.Model.Hom.fibreDeg_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:09.151862+00:00
-- url     : https://prove2.me/submissions/c8610996-9e6c-42c6-be5b-557115508e2c

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_Vert_picForm_prod
import Theorems.hex_32.hex_12.Thm_GlobalTheory_Vert_pullback_firstChern
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
open GlobalTheory.Vert.Model.Hom
variable {Z Z₁ : Model O} (f : Hom Z₁ Z)
namespace GlobalTheory.Vert.Model.Hom
theorem _root_.solution {ι : Type} [Fintype ι] {L : ι → LB Z₁.X} (hL : ∀ i, (L i).IsLB) :
    f.fibreDeg (∏ i, c1 (L i) (hL i)) = if Fintype.card ι = f.relDim then
      (interNum f.fnField (structureModule f.genFibre) fun i => (L i).pull f.genFibreι : ℚ)
      else 0 := by
  have h := fun i => Semi.LB.isLB_pull (hL i) f.genFibreι
  rw [interNum_eq_multiDiff _ _ h, ← picForm_prod f.diffVanish_genFibre, fibreDeg,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => pullback_firstChern _ (hL i) (h i))
end GlobalTheory.Vert.Model.Hom
