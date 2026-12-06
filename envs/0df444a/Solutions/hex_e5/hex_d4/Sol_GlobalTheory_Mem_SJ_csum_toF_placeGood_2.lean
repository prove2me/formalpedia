-- Prove2me | solution 2 for GlobalTheory.Mem.SJ.csum_toF_placeGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:08.480292+00:00
-- url     : https://prove2.me/submissions/0a781d30-7c8e-4ab8-a206-7d1b352ca988

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Theorems.hex_20.hex_52.Thm_GlobalTheory_Mem_SJ_toF_eq_placeGood
import Theorems.hex_d2.hex_52.Thm_GlobalTheory_Mem_SJ_csum_placeGood
import Theorems.hex_9a.hex_ed.Thm_Formalism_IndefR_Cx_BlockGood_csum_toF
import Theorems.hex_7b.hex_b8.Thm_Formalism_IndefR_Cx_CSDForm_csumForm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace GlobalTheory.Mem.SJ
theorem _root_.solution (Z : Submodule K B.S.Forms) (hdet : IsUnit (B.HZ ℓ Z).det) (x : Fin (B.dZ ℓ Z) → K)
    (y : Fin (B.nV ℓ) → K) :
    CSDForm.csumForm B.S (B.toF ℓ Z x) (placeGood B ℓ y) =
      CSDForm.csumForm B.S (B.toF ℓ Z x) (B.toF ℓ Z ((B.Pq ℓ Z).mulVec y)) := by
  have e1 : CSDForm.csumForm B.S (B.toF ℓ Z x) (placeGood B ℓ y) =
      (Nat.card ℓ.P : K) * (star ((B.zE ℓ Z).mulVec x) ⬝ᵥ (B.HV ℓ).mulVec y) := by
    rw [toF_eq_placeGood, csum_placeGood]
  have e2 : CSDForm.csumForm B.S (B.toF ℓ Z x) (B.toF ℓ Z ((B.Pq ℓ Z).mulVec y)) =
      (Nat.card ℓ.P : K) * (star x ⬝ᵥ (B.HZ ℓ Z).mulVec ((B.Pq ℓ Z).mulVec y)) := by
    rw [CSDForm.csumForm_apply, BlockGood.csum_toF]
  have hP : B.HZ ℓ Z * B.Pq ℓ Z = (B.zE ℓ Z).conjTranspose * B.HV ℓ := by
    show B.HZ ℓ Z * ((B.HZ ℓ Z)⁻¹ * ((B.zE ℓ Z).conjTranspose * B.HV ℓ)) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [e1, e2]
  congr 1
  rw [Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
end GlobalTheory.Mem.SJ
