-- Prove2me | solution 1 for HKOT23.BHH.global_moment_invariant_iff_permutationSpan
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:55.319552+00:00
-- url     : https://prove2.me/submissions/22d2eea9-30fb-4b23-b2f6-6264e0bcf789

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_0d.hex_58.Def_HKOT23Verified_HKOT23GlobalMomentInvariantSpan
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
import Theorems.hex_d0.hex_f2.Thm_HKOT23_BHH_unitaryMomentMap_vectorization
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    (tensorPower A r).conjTranspose=tensorPower A.conjTranspose r := by
  ext i j
  simp [tensorPower,Matrix.conjTranspose_apply,map_prod]



theorem tensorPower_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (r : ℕ) :
    tensorPower A r ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,tensorPower_conjTranspose,← tensorPower_mul]
  rw [← Matrix.star_eq_conjTranspose,hA.1,tensorPower_one]

end HKOT23.GKKT

namespace HKOT23





end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)









theorem momentVectorization_injective (d k : ℕ) :
    Function.Injective (momentVectorization d k) := by
  intro M N h
  ext i j
  have he := congrArg (fun v : EuclideanSpace ℂ (HKOT23.MomentIndex d k) =>
    v.ofLp ((momentPairEquiv d k).symm (i,j))) h
  simpa only [momentVectorization,WithLp.ofLp_toLp,Equiv.apply_symm_apply] using he

theorem momentVectorization_surjective (d k : ℕ) :
    Function.Surjective (momentVectorization d k) := by
  intro v
  refine ⟨(fun i j => v.ofLp ((momentPairEquiv d k).symm (i,j))),?_⟩
  ext x
  simp only [momentVectorization,WithLp.ofLp_toLp,Prod.mk.eta,Equiv.symm_apply_apply]





/-- A moment-invariant vector corresponds exactly to a matrix commuting
with the tensor-power unitary. The subsequent Schur--Weyl characterization
of all such matrices is a separate theorem, not an assumption here. -/
theorem unitaryMomentMap_fixed_iff_commutes {d k : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ) :
    HKOT23.unitaryMomentMap d k U (momentVectorization d k M)=momentVectorization d k M ↔
      tensorPower U.val (k+1)*M=M*tensorPower U.val (k+1) := by
  classical
  rw [unitaryMomentMap_vectorization,(momentVectorization_injective d k).eq_iff]
  exact unitary_conjugation_fixed_iff _ M (HKOT23.GKKT.tensorPower_unitary U.val U.property (k+1))

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem solution (d k : ℕ)
    (x : HKOT23.MomentIndex d k → ℂ) :
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      HKOT23.unitaryMomentMap d k U (WithLp.toLp 2 x)=WithLp.toLp 2 x) ↔
        x ∈ HKOT23.BHH.permutationMomentSpan d k := by
  constructor
  · intro hx
    obtain ⟨M,hM⟩ := HKOT23.BHH.momentVectorization_surjective d k (WithLp.toLp 2 x)
    have hcomm (U : Matrix.unitaryGroup (Fin d) ℂ) :
        tensorPower U.val (k+1)*M=M*tensorPower U.val (k+1) := by
      apply (HKOT23.BHH.unitaryMomentMap_fixed_iff_commutes U M).mp
      rw [hM]
      exact hx U
    have hs := HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span M hcomm
    have hle : Submodule.span ℂ (Set.range (permutationOp d (k+1))) ≤
        (HKOT23.BHH.permutationMomentSpan d k).comap (HKOT23.BHH.momentVectorizationLinear d k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨π,rfl⟩
      exact Submodule.subset_span ⟨π,rfl⟩
    have he := hle hs
    change (HKOT23.BHH.momentVectorization d k M).ofLp ∈ HKOT23.BHH.permutationMomentSpan d k at he
    rw [hM] at he
    exact he
  · intro hx U
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨π,rfl⟩ := hx
      simp only [WithLp.toLp_ofLp]
      apply (HKOT23.BHH.unitaryMomentMap_fixed_iff_commutes U _).mpr
      exact (HKOT23.BHH.permutation_tensorPower_commute U.val (k+1) π).symm
    | zero => simp
    | add x y hx hy ihx ihy => simp only [WithLp.toLp_add,map_add,ihx,ihy]
    | smul c x hx ih => simp only [WithLp.toLp_smul,map_smul,ih]
