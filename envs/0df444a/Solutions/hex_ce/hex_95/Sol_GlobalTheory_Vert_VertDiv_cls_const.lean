-- Prove2me | solution 1 for GlobalTheory.Vert.VertDiv.cls_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:09.793347+00:00
-- url     : https://prove2.me/submissions/8a680340-b92a-4c71-a8f1-1550a72dc6f8

import Mathlib
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Theorems.hex_cb.hex_b9.Thm_GlobalTheory_Vert_Model_div_of_isUnit
import Theorems.hex_54.hex_42.Thm_GlobalTheory_Vert_VertDiv_IsIsom_isSum
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_88.hex_40.Thm_GlobalTheory_Vert_VertDiv_IsSum_ofEff_sub
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_Vert_VertDiv_extends_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
namespace GlobalTheory.Vert
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
attribute [local instance] Model.isIntegral Model.flat
namespace VertDiv
open Model
variable {O} {Z : Model O} (P P' P'' : VertDiv Z)
variable {P P' P''} {g g' g'' : O} {s : P.M.Sec} {s' : P'.M.Sec} {s'' : P''.M.Sec}
theorem Extends.cls_eq (h : P.Extends g s) (hg : g ≠ 0) :
    P.cls = Model.ofEff (h.eff hg) - Z.div g hg :=
  ((IsIsom.refl P).isSum.ofEff_sub h _ _ hg _ _).trans
    ((congrArg _ (cls_zero Z)).trans (add_zero _))
end VertDiv
end GlobalTheory.Vert
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
namespace GlobalTheory.Vert
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
attribute [local instance] Model.isIntegral Model.flat
namespace VertDiv
open Model
variable {O} {Z : Model O} (P P' P'' : VertDiv Z)
variable {P P' P''} {g g' g'' : O} {s : P.M.Sec} {s' : P'.M.Sec} {s'' : P''.M.Sec}
theorem Extends.cls_eq_ofEff (h : P.Extends 1 s) : P.cls = Model.ofEff (h.eff one_ne_zero) := by
  rw [h.cls_eq one_ne_zero, Z.div_of_isUnit isUnit_one, sub_zero]
end VertDiv
end GlobalTheory.Vert
end
end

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
open GlobalTheory GlobalTheory.Vert
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
attribute [instance] _root_.GlobalTheory.Vert.Model.isIntegral _root_.GlobalTheory.Vert.Model.flat
open GlobalTheory.Vert.VertDiv
open Model
variable {O} {Z : Model O} (P P' P'' : VertDiv Z)
variable {P P' P''} {g g' g'' : O} {s : P.M.Sec} {s' : P'.M.Sec} {s'' : P''.M.Sec}
variable (Z)
theorem solution (g : O) (hg : g ≠ 0) : (const Z g hg).cls = Z.div g hg := by
  have h : (const Z g hg).Extends 1 ⟨fun _ => Z.const g, fun _ _ => (one_mul _).symm⟩ :=
    extends_one rfl
  exact h.cls_eq_ofEff
