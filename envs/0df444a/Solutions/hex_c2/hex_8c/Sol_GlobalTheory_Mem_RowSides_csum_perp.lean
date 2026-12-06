-- Prove2me | solution 1 for GlobalTheory.Mem.RowSides.csum_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:02.58597+00:00
-- url     : https://prove2.me/submissions/83cfba18-a47e-4175-9099-400d0a0b3acc

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunIffRowSlopeBound
import Definitions.hex_1c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfRangeEq
import Theorems.hex_ac.hex_b6.Thm_GlobalTheory_Mem_RowSides_goodForm_apply
import Theorems.hex_4b.hex_a1.Thm_GlobalTheory_Mem_RowSides_csum_eq_dot
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_DIV_BlockDat_exists_vE_of_fix
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_DIV_BlockDat_gaOp_fix
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_b5.hex_c6.Thm_Formalism_L2_DIV_BlockDat_ker_Pq
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_32.hex_5a.Thm_Formalism_L2_DIV_group_action_matrix_adjoint
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.BasicNotions
open scoped Matrix InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowSides
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
variable {B ℓ} {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s) (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ)
include hv0 h hX
namespace GlobalTheory.Mem.RowSides
theorem _root_.solution {Z : Submodule K B.S.Forms} (hZ : ∀ g, ∀ z ∈ Z, B.r g z ∈ Z) {z : B.S.Forms} (hz : z ∈ Z)
    {u : Fin (B.nV ℓ) → K} (hu : (B.Pq ℓ Z).mulVec u = 0) : B.S.csum z (goodForm B ℓ u) = 0 := by
  have hU : u ∈ B.U ℓ Z := by rw [← BlockDat.ker_Pq hv0 h hX]; exact hu
  set a := goodAt ℓ.X ℓ.P ℓ.ψ with ha
  have hp := good_at_spec K v0 hv0 G ℓ.X hX ℓ.P ℓ.ψ
  have hez : B.S.gaOp B.r a z ∈ Z := by
    unfold CSD.gaOp
    rw [LinearMap.sum_apply]
    exact Z.sum_mem fun t _ => Z.smul_mem _ (hZ t z hz)
  obtain ⟨w, hw⟩ := B.exists_vE_of_fix ℓ (φ := B.S.gaOp B.r a z) (by rw [← B.gaOp_mul, hp.idem])
  have hw0 : w ∈ B.Z0 ℓ Z := (B.mem_goodPart_iff ℓ Z w).2 (hw ▸ hez)
  have h0 := hU w hw0
  rw [RationalHermitianForm.hform_eq_dot] at h0
  have hH : B.HV ℓ = (Nat.card ℓ.P : K)⁻¹ • ((B.vE ℓ)ᴴ * B.S.H * B.vE ℓ) := rfl
  have hc : ((Nat.card ℓ.P : K)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_zero, or_iff_right hc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h0
  have hfix := B.gaOp_fix ℓ hp.idem u
  have hadj := group_action_matrix_adjoint K B.S G B.r h.act a
  rw [hp.selfAdj] at hadj
  have hw' : (B.vE ℓ).mulVec w = (B.S.gaMat B.r a).mulVec (B.S.basis.equivFun z) := by
    rw [CSD.gaMat_mulVec_equivFun, ← hw, LinearEquiv.apply_symm_apply]
  rw [csum_eq_dot, goodForm_apply, ← hfix, ← CSD.gaMat_mulVec_equivFun, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    ← hadj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← hw']
  exact h0
end GlobalTheory.Mem.RowSides
