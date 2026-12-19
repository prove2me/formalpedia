-- Prove2me | solution 1 for CVQKD.Discrete.shift_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:44.826462+00:00
-- url     : https://prove2.me/submissions/39c33b42-9bb9-4ae7-b72a-418b5f95fc9e

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_f0.hex_f8.Thm_CVQKD_Discrete_pairShift_projection
import Theorems.hex_f4.hex_70.Thm_CVQKD_Discrete_photon_adjoint

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable {n : ℕ} (hn : 0 < n)
include hn

private theorem shift_forward (m : ℕ) (P : ℕ → Prop) (x : CanonicalCopy n) :
    photons (ABModes n) P (((pairShift n)^m) x) =
      ((pairShift n)^m) (photons (ABModes n) (fun d => P (d + 2*m)) x) := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', radial_product,← comp_apply,← pairShift_projection hn,comp_apply,ih,
      radial_product]
    have he (d : ℕ) : d + 2*m + 2 = d + 2*(m+1) := by omega
    simp_rw [he]

private theorem shift_backward (a : ℕ) (P : ℕ → Prop) (x : CanonicalCopy n) :
    ((adjoint (pairShift n))^a) (photons (ABModes n) P x) =
    photons (ABModes n) (fun d => P (d + 2*a)) (((adjoint (pairShift n))^a) x) := by
  have he : photons (ABModes n) P ∘L ((pairShift n)^a) =
      ((pairShift n)^a) ∘L photons (ABModes n) (fun d => P (d+2*a)) := by
    ext z : 1
    exact shift_forward hn a P z
  have h := congrArg (adjoint : (CanonicalCopy n →L[ℂ] CanonicalCopy n) → _) he
  rw [adjoint_comp,adjoint_comp,photon_adjoint,photon_adjoint,power_adjoint] at h
  exact DFunLike.congr_fun h x
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {n : ℕ} (hn : 0 < n)
include hn

theorem solution (K : ℕ) (x : CanonicalCopy n)
    (hx : photons (ABModes n) (· ≤ K) x = x) :
    ((adjoint (pairShift n))^(K+1)) x = 0 := by
  rw [← hx]
  rw [shift_backward hn]
  apply lp.ext
  funext d
  rw [photons,occupationProjection_apply,if_neg (by omega : ¬ d.degree + 2*(K+1) ≤ K)]
  rfl
