-- Prove2me | solution 1 for HKOT23.BHH.actual_chain_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:08.507862+00:00
-- url     : https://prove2.me/submissions/d1c576d7-635a-48f4-b7a2-c92e6d235294

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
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
import Theorems.hex_8b.hex_94.Thm_HKOT23_BHH_ambientPrefixGround_full
import Theorems.hex_fa.hex_c1.Thm_HKOT23_BHH_ambient_chain_energy_bound
import Theorems.hex_e9.hex_a7.Thm_HKOT23_BHH_placedHaarMoment_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix

namespace HKOT23.BHH

theorem placedHaarMoment_isStarProjection {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    IsStarProjection (placedHaarMoment hb edge k) := by
  apply isStarProjection_iff'.mpr
  exact ⟨placedHaarMoment_idempotent hb edge k,(placedHaarMoment_selfAdjoint hb edge k).star_eq⟩

theorem restrictedMomentHamiltonian_toCLM {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)) (restrictedMomentHamiltonian hb k s)=
      ∑ edge : s,(1-placedHaarMoment hb edge.val k) := by
  let F := Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)
  change F (∑ edge : s,(1-placedHaarProjector hb edge.val k))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro edge _
  exact (F.map_sub 1 _).trans
    (congrArg₂ (fun A B => A-B) F.map_one (F.apply_symm_apply _))

theorem fullMomentHamiltonian_toCLM {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)) (localMomentHamiltonian hb k)=
      ∑ edge : Fin (b-1),(1-placedHaarMoment hb edge k) := by
  have hH : restrictedMomentHamiltonian hb k Finset.univ=localMomentHamiltonian hb k := by
    simp [restrictedMomentHamiltonian,localMomentHamiltonian]
  have hT := restrictedMomentHamiltonian_toCLM hb k Finset.univ
  rw [hH] at hT
  exact hT.trans (Finset.sum_attach Finset.univ
    (fun edge => 1-placedHaarMoment hb edge k))

/-- Actual restricted Hamiltonian energies are sums of squared residuals
of the same placed Haar projectors used by the ambient ground model. -/
theorem restrictedMomentHamiltonian_energy {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :
    (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ)) (restrictedMomentHamiltonian hb k s) x)).re=
      ∑ edge ∈ s,‖(1-placedHaarMoment hb edge k) x‖^2 := by
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex (2^b) k => ℂ)))
  rw [restrictedMomentHamiltonian_toCLM,projection_sum_energy _
    (fun edge : s => placedHaarMoment_isStarProjection hb edge.val k)]
  exact Finset.sum_attach s (fun edge => ‖(1-placedHaarMoment hb edge k) x‖^2)



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (k ell : ℕ) (hell : 0 < ell)
    (eps gamma : ℝ) (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hsmall : eps*Real.sqrt (2*ell:ℕ) ≤ 1)
    (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k))
    (hx : (Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.localGroundProjection hb k) x=0)
    (hmix : ∀ i : Fin (b-1),2*ell ≤ i.val →
      ‖HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i
        (HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) i x)‖ ≤
      eps*‖HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) i x‖)
    (hlocal : ∀ i : Fin (b-1),
      gamma*‖(1-HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i) x‖^2 ≤
        (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ))
          (HKOT23.BHH.restrictedMomentHamiltonian hb k (HKOT23.BHH.martingaleEdgeSet (b-1) ell i)) x)).re) :
    gamma/(2*ell:ℕ)*(1-eps*Real.sqrt (2*ell:ℕ))^2*‖x‖^2 ≤
      (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.localMomentHamiltonian hb k) x)).re := by
  rw [HKOT23.BHH.fullMomentHamiltonian_toCLM]
  apply HKOT23.BHH.ambient_chain_energy_bound _ (fun edge => HKOT23.BHH.placedHaarMoment_isStarProjection hb edge k)
    (fun i j hij => HKOT23.BHH.placedHaarMoment_commute hb i j k hij)
    ell hell eps gamma heps hgamma hsmall x
  · rwa [HKOT23.BHH.ambientPrefixGround_full hb k]
  · exact hmix
  · intro i
    simpa only [HKOT23.BHH.restrictedMomentHamiltonian_energy] using hlocal i
