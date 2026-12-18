-- Prove2me | solution 1 for GlobalTheory.OpenOmega.one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:40.633551+00:00
-- url     : https://prove2.me/submissions/072bc2c7-ccc8-4eb9-8a90-fbee1ef9f7b2

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsSurjectiveOpenNearZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega
namespace GlobalTheory.OpenOmega
theorem _root_.solution {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] :
    (1 : SpAlg R R ⟶ G).left = η[G].left := by
  have hu : (toUnit (Over.mk (spMap (algebraMap R R)))).left = 𝟙 (Sp R) := by
    rw [Over.toUnit_left]; exact Spec.map_id _
  change (toUnit (Over.mk (spMap (algebraMap R R)))).left ≫ η[G].left = _
  erw [hu]
  exact Category.id_comp _
end GlobalTheory.OpenOmega
