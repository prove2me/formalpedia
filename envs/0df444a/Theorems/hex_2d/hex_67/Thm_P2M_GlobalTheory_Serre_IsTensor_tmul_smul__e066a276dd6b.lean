-- Prove2me | Theorems.hex_2d.hex_67.Thm_P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b
-- name    : P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:17:21.934308+00:00
-- url     : https://prove2.me/theorems/2d67ab58-f6d1-4160-b1eb-fd9e68969026
-- title:
--   P2 M Global Theory Serre Is Tensor tmul smul  e066a276dd6b: P2 M Global Theory Serre Is Tensor tmul smul  e066a276dd6b
-- statement:
--   The P2 M Global Theory Serre Is Tensor tmul smul  e066a276dd6b construction uses the P2 M Global Theory Serre Is Tensor tmul smul  e066a276dd6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L305-L306

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
open GlobalTheory.Serre.IsTensor
variable {O : Type} [CommRing O]
  {G G' G'' H H' H'' : Over S} [GrpObj G] [GrpObj G'] [GrpObj G''] [GrpObj H] [GrpObj H']
  [GrpObj H''] [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj G''] [IsCommMonObj H]
  [IsCommMonObj H'] [IsCommMonObj H'']
  {a : OAct O G} {a' : OAct O G'} {a'' : OAct O G''} {b : OAct O H} {b' : OAct O H'}
  {b'' : OAct O H''}
  {M M' M'' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T T' : Over S}
variable (h : IsTensor H b G a M)

theorem P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b (c : O) (m : M) : h.tmul (c • m) = a.act c ≫ h.tmul m := by sorry

alias «GlobalTheory».«Serre».«IsTensor».«tmul_smul'» := P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b
