-- Prove2me | solution 1 for HKOT23.BHH.actual_split_ground_mixing
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:26:34.31599+00:00
-- url     : https://prove2.me/submissions/15ae9a5c-f2d9-4cbc-8774-48695d7632e3

import Definitions.hex_29.hex_d4.Def_HKOT23Verified_HKOT23ActualSplitMixing
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_19.hex_cc.Thm_HKOT23_BHH_actual_chain_ground_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_a3.hex_2f.Thm_HKOT23_BHH_unconditional_split_projection_mixing
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.actualSplitNorm
attribute [local instance] HKOT23.BHH.actualSplitInner
attribute [local instance] HKOT23.BHH.actualSplitComplete
attribute [local instance] HKOT23.BHH.actualSplitPairComplete
attribute [local instance] HKOT23.BHH.actualSplitLeftComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH



theorem singletonWordIsometry_tensorVector {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) : singletonWordIsometry I v=tensorVector v 1 := by
  ext x
  simp [singletonWordIsometry,LinearIsometryEquiv.piLpCongrLeft_apply,tensorVector,
    Equiv.piCongrLeft',Equiv.funUnique]







theorem suffixWordJoin_tensorVector {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (ell : ℕ) :
    suffixWordJoin I ell (tensorVector v ell ⊗ₜ[ℂ] v)=tensorVector v (ell+1) := by
  change wordTensorJoin ell 1
    (tensorVector v ell ⊗ₜ[ℂ] singletonWordIsometry I v)=_
  rw [singletonWordIsometry_tensorVector,wordTensorJoin_tensorVector]



theorem splitWordJoin_tensorVector {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (n ell : ℕ) :
    splitWordJoin I n ell (tensorVector v n ⊗ₜ[ℂ] (tensorVector v ell ⊗ₜ[ℂ] v))=
      tensorVector v (n+(ell+1)) := by
  change wordTensorJoin n (ell+1)
    (tensorVector v n ⊗ₜ[ℂ] suffixWordJoin I ell (tensorVector v ell ⊗ₜ[ℂ] v))=_
  rw [suffixWordJoin_tensorVector,wordTensorJoin_tensorVector]

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH










theorem pullback_chainGround_eq_frameSpan {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b k : ℕ) (hb : 2 ≤ b)
    (v : Equiv.Perm (Fin (k+1)) → E)
    (e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin b → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))))
    (h : ∀ π,e (v π)=tensorVector (permutationVector 2 (k+1) π) b) :
    e.conjStarAlgEquiv.symm (chainGroundOperator b hb k)=frameSpanProjection v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have he : e.conjStarAlgEquiv (frameSpanProjection v)=chainGroundOperator b hb k := by
    rw [frameSpanProjection_conj]
    simp only [chainGroundOperator,actual_chain_ground_eq_spanProjection,h]
  calc
    _ = e.conjStarAlgEquiv.symm (e.conjStarAlgEquiv (frameSpanProjection v)) :=
      congrArg e.conjStarAlgEquiv.symm he.symm
    _ = _ := e.conjStarAlgEquiv.symm_apply_apply _







theorem actualSplitLocalGround_eq (n ell : ℕ) (h : 2 ≤ ell+1) (k : ℕ) :
    actualSplitLocalGround n ell h k=splitLocalProjection (permutationVector 2 (k+1)) n ell := by
  dsimp only [actualSplitLocalGround,splitLocalProjection]
  congr 1
  exact pullback_chainGround_eq_frameSpan _ _ h _ (suffixWordJoin _ ell)
    (fun π => suffixWordJoin_tensorVector _ ell)

theorem actualSplitPrefixGround_eq (n ell : ℕ) (h : 2 ≤ n+ell) (k : ℕ) :
    actualSplitPrefixGround n ell h k=splitPrefixProjection (permutationVector 2 (k+1)) n ell := by
  have hp : tensorBlockGround n ell h k=frameSpanProjection
      (fun π => tensorVector (permutationVector 2 (k+1) π) n ⊗ₜ[ℂ]
        tensorVector (permutationVector 2 (k+1) π) ell) :=
    pullback_chainGround_eq_frameSpan _ _ h _ (wordTensorJoin n ell)
      (fun π => wordTensorJoin_tensorVector _ n ell)
  change _=_
  simp only [actualSplitPrefixGround,splitPrefixProjection,hp]

theorem actualSplitGlobalGround_eq (n ell : ℕ) (h : 2 ≤ n+(ell+1)) (k : ℕ) :
    actualSplitGlobalGround n ell h k=splitGlobalProjection (permutationVector 2 (k+1)) n ell :=
  pullback_chainGround_eq_frameSpan _ _ h _ (splitWordJoin _ n ell)
    (fun π => splitWordJoin_tensorVector _ n ell)



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.actualSplitNorm
attribute [local instance] HKOT23.BHH.actualSplitInner
attribute [local instance] HKOT23.BHH.actualSplitComplete
attribute [local instance] HKOT23.BHH.actualSplitPairComplete
attribute [local instance] HKOT23.BHH.actualSplitLeftComplete

theorem solution (k n : ℕ)
    (hn : HKOT23.BHH.safeMixingWindow (k+1)-1 ≤ n)
    (hL : 2 ≤ HKOT23.BHH.safeMixingWindow (k+1)+1)
    (hQ : 2 ≤ n+HKOT23.BHH.safeMixingWindow (k+1))
    (hR : 2 ≤ n+(HKOT23.BHH.safeMixingWindow (k+1)+1)) :
    ‖HKOT23.BHH.actualSplitLocalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hL k*
      (HKOT23.BHH.actualSplitPrefixGround n (HKOT23.BHH.safeMixingWindow (k+1)) hQ k-
        HKOT23.BHH.actualSplitGlobalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hR k)‖ ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow (k+1))) := by
  rw [HKOT23.BHH.actualSplitLocalGround_eq,HKOT23.BHH.actualSplitPrefixGround_eq,HKOT23.BHH.actualSplitGlobalGround_eq]
  exact HKOT23.BHH.unconditional_split_projection_mixing (by omega) n hn
