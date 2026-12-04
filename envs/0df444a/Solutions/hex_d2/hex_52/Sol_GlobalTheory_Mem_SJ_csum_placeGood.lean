-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.csum_placeGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:07.038521+00:00
-- url     : https://prove2.me/submissions/78b4ada5-2d15-4627-9dc7-2c599838b570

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
import Theorems.hex_9a.hex_ed.Thm_Formalism_IndefR_Cx_BlockGood_csum_toF
import Theorems.hex_7b.hex_b8.Thm_Formalism_IndefR_Cx_CSDForm_csumForm_apply
import Theorems.hex_be.hex_db.Thm_Formalism_L2_DIV_BlockDat_exists_zE
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff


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
theorem _root_.solution (x y : Fin (B.nV ℓ) → K) :
    CSDForm.csumForm B.S (placeGood B ℓ x) (placeGood B ℓ y) =
      (Nat.card ℓ.P : K) * (star x ⬝ᵥ (B.HV ℓ).mulVec y) := by
  have hmem : ∀ w : Fin (B.nV ℓ) → K, w ∈ B.Z0 ℓ ⊤ := fun w => by
    show w ∈ B.inV0 ℓ ⊤
    rw [BlockDat.mem_goodPart_iff]
    exact Submodule.mem_top
  obtain ⟨x', rfl⟩ := B.exists_zE ℓ ⊤ (hmem x)
  obtain ⟨y', rfl⟩ := B.exists_zE ℓ ⊤ (hmem y)
  rw [← toF_eq_placeGood, ← toF_eq_placeGood, CSDForm.csumForm_apply, BlockGood.csum_toF]
  congr 1
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl
end GlobalTheory.Mem.SJ
