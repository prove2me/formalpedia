-- Prove2me | solution 1 for GlobalTheory.IsogFiniteFlat.apply_genericPoint_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:30:08.677881+00:00
-- url     : https://prove2.me/submissions/b2433681-f32c-4508-b8d7-d13c83f4db79

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
import Definitions.hex_8c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatAbelianSchemeHomOfQuasiInverse
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_94.hex_af.Thm_GlobalTheory_FiniteEndFlat_strictMono_of_locallyQuasiFinite
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogFiniteFlat
open GlobalTheory.UnramifiedEndFlat GlobalTheory.FiniteEndFlat
namespace GlobalTheory.IsogFiniteFlat
theorem _root_.solution {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (g : Y ⟶ X) [LocallyQuasiFinite g]
    (h : g (f (genericPoint X)) = genericPoint X) : f (genericPoint X) = genericPoint Y := by
  have hs := strictMono_of_locallyQuasiFinite g
  have h1 : genericPoint Y ⤳ f (genericPoint X) := genericPoint_specializes _
  have h2 : g (genericPoint Y) ⤳ genericPoint X := by
    rw [← h]; exact h1.map g.continuous
  have h3 : g (genericPoint Y) = genericPoint X :=
    (h2.antisymm (genericPoint_specializes _)).eq
  by_contra hne
  have hlt : f (genericPoint X) < genericPoint Y := lt_of_le_not_ge h1 fun h' =>
    hne (h1.antisymm (show f (genericPoint X) ⤳ genericPoint Y from h')).eq.symm
  have := hs hlt
  rw [h3, h] at this
  exact lt_irrefl _ this
end GlobalTheory.IsogFiniteFlat
