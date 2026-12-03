-- Prove2me | solution 1 for HKOT23.BHH.ambient_chain_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:03.265288+00:00
-- url     : https://prove2.me/submissions/1ffa1be2-8bfa-404b-b891-633423a74175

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
import Theorems.hex_1d.hex_1d.Thm_HKOT23_BHH_ambientWindowGround_boundary
import Theorems.hex_ea.hex_30.Thm_HKOT23_BHH_ambientWindowGround_outside_commute
import Theorems.hex_bf.hex_54.Thm_HKOT23_BHH_consecutive_window_gap_bound
import Theorems.hex_1c.hex_99.Thm_HKOT23_BHH_martingaleEdgeSet_energy_overlap
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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

theorem edgeGroundProjection_empty (P : J → E →L[ℂ] E) :
    edgeGroundProjection P ∅=1 := by
  simp [edgeGroundProjection,edgeGroundSpace,Submodule.starProjection_top']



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
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem prefixEdgeSet_mono (N : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    prefixEdgeSet N n ⊆ prefixEdgeSet N m := by
  intro j hj
  simp only [prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  omega









variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]





theorem ambientPrefixGround_zero (P : Fin N → E →L[ℂ] E) : ambientPrefixGround P 0=1 := by
  simpa [ambientPrefixGround,prefixEdgeSet] using edgeGroundProjection_empty P

theorem ambientPrefixGround_nested (P : Fin N → E →L[ℂ] E) (i j : ℕ) (hij : i ≤ j) :
    ambientPrefixGround P i*ambientPrefixGround P j=ambientPrefixGround P j ∧
      ambientPrefixGround P j*ambientPrefixGround P i=ambientPrefixGround P j :=
  edgeGroundProjection_nested P (prefixEdgeSet_mono N hij)





end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem starProjection_norm_sq_eq_re_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : IsStarProjection P) (x : E) :
    ‖P x‖^2=(inner ℂ x (P x)).re := by
  have hPx : P (P x)=P x := congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq
  calc
    _ = (inner ℂ (P x) (P x)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ x (P (P x))).re :=
      congrArg Complex.re (hP.isSelfAdjoint.isSymmetric x (P x))
    _ = _ := by rw [hPx]

/-- The quadratic form of a sum of complementary orthogonal projections
is the sum of their squared residual norms. -/
theorem projection_sum_energy {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : J → E →L[ℂ] E) (hP : ∀ j,IsStarProjection (P j)) (x : E) :
    (inner ℂ x ((∑ j,(1-P j)) x)).re=∑ j,‖(1-P j) x‖^2 := by
  simp only [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (starProjection_norm_sq_eq_re_inner _ (hP j).one_sub x).symm



end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Fin N → E →L[ℂ] E) (hP : ∀ j,IsStarProjection (P j))
    (hfar : ∀ a b : Fin N,a.val+1 < b.val ∨ b.val+1 < a.val → P a*P b=P b*P a)
    (ell : ℕ) (hell : 0 < ell) (eps gamma : ℝ)
    (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hsmall : eps*Real.sqrt (2*ell:ℕ) ≤ 1) (x : E)
    (hx : HKOT23.BHH.ambientPrefixGround P N x=0)
    (hmix : ∀ i : Fin N,2*ell ≤ i.val →
      ‖HKOT23.BHH.ambientWindowGround P ell i (HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i x)‖ ≤
        eps*‖HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i x‖)
    (hlocal : ∀ i : Fin N,gamma*‖(1-HKOT23.BHH.ambientWindowGround P ell i) x‖^2 ≤
      ∑ j ∈ HKOT23.BHH.martingaleEdgeSet N ell i,‖(1-P j) x‖^2) :
    gamma/(2*ell:ℕ)*(1-eps*Real.sqrt (2*ell:ℕ))^2*‖x‖^2 ≤
      (inner ℂ x ((∑ j,(1-P j)) x)).re := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [HKOT23.BHH.projection_sum_energy P hP]
  apply HKOT23.BHH.consecutive_window_gap_bound (HKOT23.BHH.ambientPrefixGround P)
    (fun n => (HKOT23.BHH.edgeGroundProjection_isStarProjection P _).isSelfAdjoint)
    (HKOT23.BHH.ambientPrefixGround_zero P) (HKOT23.BHH.ambientPrefixGround_nested P)
    N (2*ell) (by omega) x hx (HKOT23.BHH.ambientWindowGround P ell)
    (fun i => (HKOT23.BHH.edgeGroundProjection_isStarProjection P _).isSelfAdjoint)
    eps gamma (2*ell:ℕ) (∑ j,‖(1-P j) x‖^2) heps hgamma (by positivity) hsmall
    ?_ (fun i j hji => HKOT23.BHH.ambientWindowGround_outside_commute P
      (fun j => (hP j).isSelfAdjoint) ell hell hfar i j hji)
    (fun i => ∑ j ∈ HKOT23.BHH.martingaleEdgeSet N ell i,‖(1-P j) x‖^2) hlocal
    (HKOT23.BHH.martingaleEdgeSet_energy_overlap N ell _ (fun j => sq_nonneg _))
  intro i
  by_cases hi : 2*ell ≤ i.val
  · exact hmix i hi
  · have hz := congrArg (fun T : E →L[ℂ] E => T x)
      (HKOT23.BHH.ambientWindowGround_boundary P ell i (by omega))
    change HKOT23.BHH.ambientWindowGround P ell i
      (HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i x)=0 at hz
    rw [hz,norm_zero]
    exact mul_nonneg heps (norm_nonneg _)
