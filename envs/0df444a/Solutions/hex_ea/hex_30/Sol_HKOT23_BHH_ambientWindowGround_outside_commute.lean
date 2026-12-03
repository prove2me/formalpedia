-- Prove2me | solution 1 for HKOT23.BHH.ambientWindowGround_outside_commute
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:09.676147+00:00
-- url     : https://prove2.me/submissions/37619ec9-2ba5-4d2a-94e0-fb0f307921f4

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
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
import Theorems.hex_5d.hex_8d.Thm_HKOT23_BHH_edgeGroundProjection_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem prefixEdgeSet_mono (N : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    prefixEdgeSet N n ⊆ prefixEdgeSet N m := by
  intro j hj
  simp only [prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  omega



theorem martingaleEdgeSet_subset_prefix (N ell : ℕ) (i : Fin N) :
    martingaleEdgeSet N ell i ⊆ prefixEdgeSet N (i.val+1) := by
  intro j hj
  simp only [martingaleEdgeSet] at hj
  split_ifs at hj with hi
  · exact hj
  · simp only [backwardWindow,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    simp only [prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Nat.lt_succ_of_le hj.1





variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]













end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]



theorem mem_edgeGroundSpace (P : J → E →L[ℂ] E) (s : Finset J) (x : E) :
    x ∈ edgeGroundSpace P s ↔ ∀ j ∈ s,P j x=x := by
  simp only [edgeGroundSpace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_eq_zero]

theorem edgeGroundSpace_antitone (P : J → E →L[ℂ] E)
    {s t : Finset J} (hst : s ⊆ t) : edgeGroundSpace P t ≤ edgeGroundSpace P s := by
  intro x hx
  rw [mem_edgeGroundSpace] at hx ⊢
  exact fun j hj => hx j (hst hj)



theorem edgeGroundProjection_isStarProjection (P : J → E →L[ℂ] E) (s : Finset J) :
    IsStarProjection (edgeGroundProjection P s) := isStarProjection_starProjection





theorem edgeGroundProjection_nested (P : J → E →L[ℂ] E)
    {s t : Finset J} (hst : s ⊆ t) :
    edgeGroundProjection P s*edgeGroundProjection P t=edgeGroundProjection P t ∧
      edgeGroundProjection P t*edgeGroundProjection P s=edgeGroundProjection P t := by
  have hr : edgeGroundProjection P t*edgeGroundProjection P s=edgeGroundProjection P t :=
    Submodule.starProjection_comp_starProjection_of_le (edgeGroundSpace_antitone P hst)
  refine ⟨?_,hr⟩
  have hs := congrArg star hr
  simpa only [star_mul,(edgeGroundProjection_isStarProjection P s).isSelfAdjoint.star_eq,
    (edgeGroundProjection_isStarProjection P t).isSelfAdjoint.star_eq] using hs







end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem solution (P : Fin N → E →L[ℂ] E)
    (hP : ∀ j,IsSelfAdjoint (P j)) (ell : ℕ) (hell : 0 < ell)
    (hfar : ∀ a b : Fin N,a.val+1 < b.val ∨ b.val+1 < a.val → P a*P b=P b*P a)
    (i j : Fin N) (hji : j ∉ HKOT23.BHH.backwardWindow N (2*ell) i) :
    HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) j*HKOT23.BHH.ambientWindowGround P ell i=
      HKOT23.BHH.ambientWindowGround P ell i*HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) j := by
  have hcomm (m : ℕ) (hm : m=j.val ∨ m=j.val+1) :
      HKOT23.BHH.ambientPrefixGround P m*HKOT23.BHH.ambientWindowGround P ell i=
        HKOT23.BHH.ambientWindowGround P ell i*HKOT23.BHH.ambientPrefixGround P m := by
    by_cases hij : i.val < j.val
    · have hsub : HKOT23.BHH.martingaleEdgeSet N ell i ⊆ HKOT23.BHH.prefixEdgeSet N m :=
        (HKOT23.BHH.martingaleEdgeSet_subset_prefix N ell i).trans
          (HKOT23.BHH.prefixEdgeSet_mono N (by rcases hm with rfl|rfl <;> omega))
      exact (HKOT23.BHH.edgeGroundProjection_nested P hsub).2.trans
        (HKOT23.BHH.edgeGroundProjection_nested P hsub).1.symm
    · apply HKOT23.BHH.edgeGroundProjection_commute P hP
      intro a ha b hb
      have hsep : j.val+2*ell ≤ i.val := by
        simp only [HKOT23.BHH.backwardWindow,Finset.mem_filter,Finset.mem_univ,true_and,not_and] at hji
        have := hji (show j ≤ i by exact Nat.le_of_not_gt hij)
        omega
      have hilate : ¬ i.val < 2*ell := by omega
      simp only [HKOT23.BHH.martingaleEdgeSet,if_neg hilate,HKOT23.BHH.backwardWindow,
        Finset.mem_filter,Finset.mem_univ,true_and] at hb
      simp only [HKOT23.BHH.prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and] at ha
      apply hfar a b
      left
      rcases hm with rfl|rfl <;> omega
  rw [HKOT23.BHH.groundSpaceDifference,sub_mul,mul_sub,hcomm _ (Or.inl rfl),hcomm _ (Or.inr rfl)]
