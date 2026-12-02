-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.hermite_gram_minkowski
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:22.550899+00:00
-- url     : https://prove2.me/submissions/3f87cc7b-083a-44dc-be61-591ef894bf3c

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ba.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_nonneg
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_aa.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_nonneg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_56.hex_0d.Thm_GlobalTheory_covolume_span_basis_eq_sqrt_det_gram
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_fc.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_proof_31f7e20228db
import Theorems.hex_36.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_proof_2210cebcfdbc
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hdet : 0 < G.det)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (h : ∀ c : Fin n → ℤ, c ≠ 0 → lam ^ 2 ≤ ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * G i j) :
    (lam / √(n : ℝ)) ^ n ≤ √G.det := by
  have h0 : 0 ≤ G := hG.nonneg
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt G with hBdef
  have hs : IsSelfAdjoint B := (CFC.sqrt_nonneg G).isSelfAdjoint
  have hBt : Bᵀ = B := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hs.star_eq
  have hGB : G = Bᵀ * B := by
    rw [hBt]; exact (CFC.sqrt_mul_sqrt_self G h0).symm
  have hdB : B.det ≠ 0 := by
    intro h0'
    rw [hGB, det_mul, det_transpose, h0'] at hdet
    simp at hdet
  let a : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (fun k => B k i)
  have hin : ∀ i j, ⟪a i, a j⟫_ℝ = G i j := by
    intro i j
    rw [hGB, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [a, mul_comm]
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hz : B *ᵥ c = 0 := by
      funext k
      have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w k) hc
      simpa [a, Matrix.mulVec, dotProduct, mul_comm] using this
    have := Matrix.eq_zero_of_mulVec_eq_zero hdB hz
    intro i
    exact congrFun this i
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let bb : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbb : ∀ i, bb i = a i := fun i => by simp [bb]
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range bb)) = √G.det := by
    rw [GlobalTheory.covolume_span_basis_eq_sqrt_det_gram bb]
    congr 2
    ext i j
    rw [Matrix.gram_apply, hbb, hbb, hin]
  have hmink := GroundTheory.Heights₂.Heights.LowerBound.MinkowskiCovolumeBound.proof (EuclideanSpace ℝ (Fin n))
    (by simpa using hn) (Submodule.span ℤ (Set.range bb))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hfin, hcov] at hmink
  refine le_trans ?_ hmink
  have hfm : lam ≤ GroundTheory.Heights₂.Heights.LowerBound.firstMinimum (Submodule.span ℤ (Set.range bb)) := by
    refine le_csInf ?_ ?_
    · refine ⟨_, bb ⟨0, hn⟩, Submodule.subset_span ⟨_, rfl⟩, bb.ne_zero _, rfl⟩
    · rintro x ⟨v, hv, hv0, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hv0
      have hq := h c hc
      have hnorm : ‖∑ i, c i • bb i‖ ^ 2 = ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * G i j := by
        have e : ∑ i, c i • bb i = ∑ i, (c i : ℝ) • a i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hbb, Int.cast_smul_eq_zsmul]
        rw [e, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hin]
        ring
      rw [← hnorm] at hq
      exact (sq_le_sq₀ hlam (norm_nonneg _)).1 hq
  gcongr
end GlobalTheory.CompanionTheory.Ar.Cusp
