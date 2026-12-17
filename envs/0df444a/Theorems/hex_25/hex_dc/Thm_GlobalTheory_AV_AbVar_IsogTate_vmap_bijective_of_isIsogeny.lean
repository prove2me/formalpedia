-- Prove2me | Theorems.hex_25.hex_dc.Thm_GlobalTheory_AV_AbVar_IsogTate_vmap_bijective_of_isIsogeny
-- name    : GlobalTheory.AV.AbVar.IsogTate.vmap_bijective_of_isIsogeny
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:13:06.100749+00:00
-- url     : https://prove2.me/theorems/25dc40f1-c043-50ca-bea3-1c7f0cefe86f
-- title:
--   Isog Tate: vmap bijective of is Isogeny
-- statement:
--   The Isog Tate construction uses the vmap bijective of is Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIff.lean#L96-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIff.lean#L96-L113

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Definitions.hex_b0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHomStatement
import Definitions.hex_bf.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvarietyStatement
import Definitions.hex_e2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogenyStatement
import Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEqStatement
import Definitions.hex_7a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDimStatement
import Definitions.hex_9e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffTateModuleMapInjectiveAndIsogenyIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.AbVar.IsogTate
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.AV.AbVar.IsogTate.vmap_bijective_of_isIsogeny {A B : AbVar K} (f : A ⟶ B) (hf : IsIsogeny f) :
    Function.Bijective (vmap l f) := by sorry
