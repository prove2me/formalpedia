-- Prove2me | solution 1 for Formalism.L2.DIV.CyclotomicLifting.proj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:08.348346+00:00
-- url     : https://prove2.me/submissions/789e9fba-d201-4c06-97dd-4ca7a06c58b9

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_e2.hex_0c.Thm_Formalism_L2_DIV_orthogonal_tower_projection
import Theorems.hex_0b.hex_3b.Thm_Formalism_L2_DIV_BlockDat_lf_v_proj
import Theorems.hex_31.hex_b3.Thm_Formalism_L2_DIV_BlockDat_lf_card_inv_ne
import Theorems.hex_9d.hex_35.Thm_Formalism_L2_DIV_BlockDat_lf_z_proj
import Theorems.hex_9a.hex_c3.Thm_Formalism_L2_DIV_BlockDat_lf_fE_inj
import Theorems.hex_b8.hex_5b.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_gaMat
import Theorems.hex_04.hex_93.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_mem
import Theorems.hex_0a.hex_a0.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_of_mem
import Theorems.hex_1b.hex_b2.Thm_Formalism_L2_DIV_CyclotomicLifting_spMat_selfAdj
import Theorems.hex_b8.hex_fd.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_ext_mulVec
import Theorems.hex_0e.hex_6a.Thm_Formalism_DivisionValues_orthogonal_projection_exists
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_DIV_exists_mul_of_range_le
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_32.hex_5a.Thm_Formalism_L2_DIV_group_action_matrix_adjoint
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
namespace Formalism.L2.DIV
namespace CyclotomicLifting
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
    {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} (h : BlockHyp B ℓ v0 s) (hH : B.OkH) :
    B.fE ℓ B.ZH * (B.Pq ℓ B.ZH * B.vPr ℓ) = B.vProj ℓ * spMat h.ok.comm h.ok.split := by
  set Pm := spMat h.ok.comm h.ok.split with hPm
  set ε := B.vProj ℓ with hε
  have hpos := h.ok.hpos v0
  have hsa : Pmᴴ * B.S.H = B.S.H * Pm := spMat_selfAdj h.ok.comm h.ok.split h.conj hpos hH
  have hg := good_at_spec K v0 h.conj G ℓ.X h.irr ℓ.P ℓ.ψ
  have hεadj : εᴴ * B.S.H = B.S.H * ε := by
    have := group_action_matrix_adjoint K B.S G B.r h.ok.act (goodAt ℓ.X ℓ.P ℓ.ψ)
    rwa [hg.selfAdj] at this
  have hcomm : Pm * ε = ε * Pm := spMat_gaMat h.ok.comm h.ok.split h.ok.opG _
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ := BlockDat.lf_v_proj h
  obtain ⟨hz1, hz2⟩ := BlockDat.lf_z_proj (Z := B.ZH) h
  have hεv : ε * B.vE ℓ = B.vE ℓ := by
    rw [hε, BlockDat.vProj, ← hv3, Matrix.mul_assoc, hv1, Matrix.mul_one]

  have hinj : Function.Injective (B.fE ℓ B.ZH).mulVec := fun a b hab => BlockDat.lf_fE_inj (B := B) (ℓ := ℓ) hab
  obtain ⟨-, -, -, -, huniq⟩ := orthogonal_projection_exists K v0 h.conj _ _ B.S.H hpos (B.fE ℓ B.ZH) hinj
  have hO : IsOrthProj B.S.H (B.fE ℓ B.ZH) (B.Pq ℓ B.ZH * B.vPr ℓ) := by
    constructor
    · show B.Pq ℓ B.ZH * B.vPr ℓ * (B.vE ℓ * B.zE ℓ B.ZH) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.vPr ℓ), hv1, Matrix.one_mul, hz1]
    · have := orthogonal_tower_projection B.S.H (B.vE ℓ) (B.vPr ℓ) (B.zE ℓ B.ZH) (B.Pq ℓ B.ZH) _ (BlockDat.lf_card_inv_ne (ℓ := ℓ)) hv2 hz2
      show (B.vE ℓ * B.zE ℓ B.ZH)ᴴ * B.S.H * (1 - B.vE ℓ * B.zE ℓ B.ZH * (B.Pq ℓ B.ZH * B.vPr ℓ)) = 0
      rw [← Matrix.mul_assoc (B.vE ℓ * B.zE ℓ B.ZH)]
      exact this
  have hPr := huniq _ hO

  have hfix : (ε * Pm) * B.fE ℓ B.ZH = B.fE ℓ B.ZH := by
    apply FinitelyNonzeroLinear.ext_mulVec
    intro u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmem : (B.fE ℓ B.ZH).mulVec u ∈ B.coord B.ZH := by
      have h1 : (B.zE ℓ B.ZH).mulVec u ∈ B.Z0 ℓ B.ZH := by
        rw [← (subspace_image_spec K _ (B.Z0 ℓ B.ZH)).2]
        exact ⟨u, rfl⟩
      have h2 : (B.vE ℓ).mulVec ((B.zE ℓ B.ZH).mulVec u) ∈ B.coord B.ZH := h1
      rwa [Matrix.mulVec_mulVec] at h2
    rw [spMat_of_mem _ _ hmem]
    show ε.mulVec ((B.vE ℓ * B.zE ℓ B.ZH).mulVec u) = (B.vE ℓ * B.zE ℓ B.ZH).mulVec u
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hεv]

  have hrange : LinearMap.range (ε * Pm).mulVecLin ≤ LinearMap.range (B.fE ℓ B.ZH).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    have h1 : (ε * Pm).mulVec y ∈ LinearMap.range (B.vE ℓ).mulVecLin := by
      have hr : LinearMap.range (B.vE ℓ).mulVecLin = LinearMap.range ε.mulVecLin :=
        (image_idempotent_spec K B.S.dim (B.vProj ℓ)).2
      rw [hr, ← Matrix.mulVec_mulVec]
      exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := h1
    have h2 : (ε * Pm).mulVec y ∈ B.coord B.ZH := by
      rw [← hcomm, ← Matrix.mulVec_mulVec]
      exact spMat_mem _ _ _
    have h3 : u ∈ B.Z0 ℓ B.ZH := by
      show (B.vE ℓ).mulVecLin u ∈ B.coord B.ZH
      rw [hu]; exact h2
    rw [← (subspace_image_spec K _ (B.Z0 ℓ B.ZH)).2] at h3
    obtain ⟨u', hu'⟩ := h3
    refine ⟨u', ?_⟩
    rw [Matrix.mulVecLin_apply] at hu hu' ⊢
    show (B.vE ℓ * B.zE ℓ B.ZH).mulVec u' = _
    rw [← Matrix.mulVec_mulVec]
    show (B.vE ℓ).mulVec ((subE (B.Z0 ℓ B.ZH)).mulVec u') = _
    rw [hu', hu]
    rfl
  obtain ⟨M, hM⟩ := exists_mul_of_range_le hrange
  have hQadj : (ε * Pm)ᴴ * B.S.H = B.S.H * (ε * Pm) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hεadj, ← Matrix.mul_assoc, hsa, Matrix.mul_assoc, hcomm]
  have hk : (B.fE ℓ B.ZH)ᴴ * B.S.H * (ε * Pm) = (B.fE ℓ B.ZH)ᴴ * B.S.H := by
    rw [Matrix.mul_assoc, ← hQadj, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hfix]
  have hPQ : (B.Pq ℓ B.ZH * B.vPr ℓ) * (ε * Pm) = B.Pq ℓ B.ZH * B.vPr ℓ := by
    calc (B.Pq ℓ B.ZH * B.vPr ℓ) * (ε * Pm)
        = (((B.fE ℓ B.ZH)ᴴ * B.S.H * B.fE ℓ B.ZH)⁻¹ * ((B.fE ℓ B.ZH)ᴴ * B.S.H)) * (ε * Pm) := by rw [← hPr]
      _ = ((B.fE ℓ B.ZH)ᴴ * B.S.H * B.fE ℓ B.ZH)⁻¹ * ((B.fE ℓ B.ZH)ᴴ * B.S.H * (ε * Pm)) := Matrix.mul_assoc _ _ _
      _ = ((B.fE ℓ B.ZH)ᴴ * B.S.H * B.fE ℓ B.ZH)⁻¹ * ((B.fE ℓ B.ZH)ᴴ * B.S.H) := by rw [hk]
      _ = _ := hPr.symm
  have hMeq : M = B.Pq ℓ B.ZH * B.vPr ℓ := by
    have : (B.Pq ℓ B.ZH * B.vPr ℓ) * (ε * Pm) = M := by
      rw [hM, ← Matrix.mul_assoc, hO.1, Matrix.one_mul]
    rw [← this, hPQ]
  rw [hM, hMeq]
end CyclotomicLifting
end Formalism.L2.DIV
