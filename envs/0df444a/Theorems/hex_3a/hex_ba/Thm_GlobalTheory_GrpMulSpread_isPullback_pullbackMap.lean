-- Prove2me | Theorems.hex_3a.hex_ba.Thm_GlobalTheory_GrpMulSpread_isPullback_pullbackMap
-- name    : GlobalTheory.GrpMulSpread.isPullback_pullbackMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:15.392019+00:00
-- url     : https://prove2.me/theorems/3abaa8fe-82fb-500f-a902-a46c35e442ee
-- title:
--   Grp Mul Spread: is Pullback pullback Map
-- statement:
--   The Grp Mul Spread construction uses the is Pullback pullback Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackCompSpreadToSubring.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackCompSpreadToSubring.lean#L17-L33

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_2b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismsEqSpreadToSubring
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_70.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackCompSpreadToSubring
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrpMulSpread
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.GrpMulSpread.isPullback_pullbackMap {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} {f : S' ⟶ S}
    {F : G'.left ⟶ G.left} (cart : IsPullback F G'.hom G.hom f) :
    IsPullback (pullback.map G'.hom G'.hom G.hom G.hom F F f cart.w.symm cart.w.symm)
      (G' ⊗ G').hom (G ⊗ G).hom f := by sorry
