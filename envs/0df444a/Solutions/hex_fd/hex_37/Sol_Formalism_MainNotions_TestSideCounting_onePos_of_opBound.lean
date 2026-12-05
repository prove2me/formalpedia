-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.onePos_of_opBound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:09:15.259263+00:00
-- url     : https://prove2.me/submissions/1d329021-f6e4-486c-916d-581c1f4cdaba

import Definitions.hex_4a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
import Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
import Definitions.hex_12.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePos
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_91.hex_99.Thm_Formalism_L2_G_Model_TS_Top_nondegK
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
import Theorems.hex_7b.hex_40.Thm_Formalism_MainNotions_TestSideCounting_cForm_apply
import Theorems.hex_e9.hex_a6.Thm_Formalism_MainNotions_TestSideCounting_mem_Hd_iff
import Theorems.hex_d9.hex_6a.Thm_Formalism_MainNotions_TestSideCounting_nuL_anti
import Theorems.hex_91.hex_1c.Thm_Formalism_MainNotions_TestSideCounting_onePos_of
import Theorems.hex_85.hex_0f.Thm_Formalism_MainNotions_TestSideCounting_restAdj
import Theorems.hex_7e.hex_aa.Thm_Formalism_MainNotions_TestSideCounting_restStab
import Theorems.hex_b1.hex_ae.Thm_Formalism_MainNotions_TestSideCounting_theta_inj_Hd
import Theorems.hex_2e.hex_c6.Thm_Formalism_MainNotions_TestSideCounting_theta_mem
import Theorems.hex_6a.hex_d8.Thm_Formalism_MainNotions_TestSideCounting_uniqV
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
section general
variable {σ R : Type*} [CommRing R]
lemma fockR_eq_sum (f g : MvPolynomial σ R) (s : Finset (σ →₀ ℕ)) (h : f.support ⊆ s) :
    fockR f g = ∑ m ∈ s, f.coeff m * g.coeff m * ((∏ k ∈ m.support, (m k).factorial : ℕ) : R) := by
  unfold fockR
  apply Finset.sum_subset h
  intro m _ hm
  simp [MvPolynomial.notMem_support_iff.mp hm]
end general
end Formalism.L2.G.Model.TS
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
section general
variable {σ R : Type*} [CommRing R]
lemma fockR_add_left (f f' g : MvPolynomial σ R) :
    fockR (f + f') g = fockR f g + fockR f' g := by
  classical
  rw [fockR_eq_sum _ _ (f.support ∪ f'.support) MvPolynomial.support_add,
    fockR_eq_sum f g (f.support ∪ f'.support) Finset.subset_union_left,
    fockR_eq_sum f' g (f.support ∪ f'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [coeff_add]; ring
end general
end Formalism.L2.G.Model.TS
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
section general
variable {σ R : Type*} [CommRing R]
lemma fockR_smul_left (c : R) (f g : MvPolynomial σ R) :
    fockR (c • f) g = c * fockR f g := by
  classical
  rw [fockR_eq_sum _ _ f.support (MvPolynomial.support_smul), fockR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [coeff_smul, smul_eq_mul]; ring
end general
end Formalism.L2.G.Model.TS
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
section general
variable {σ R : Type*} [CommRing R]
lemma fockR_symm (f g : MvPolynomial σ R) : fockR f g = fockR g f := by
  classical
  rw [fockR_eq_sum f g (f.support ∪ g.support) Finset.subset_union_left,
    fockR_eq_sum g f (f.support ∪ g.support) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring
end general
end Formalism.L2.G.Model.TS
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
theorem fock_pairing_bilinear : FockRBilin := fun _ _ _ f f' g a =>
  ⟨fockR_add_left f f' g, fockR_smul_left a f g, fockR_symm f g⟩
end Formalism.L2.G.Model.TS
end
end
section
namespace Formalism.L2.G.Model.TS.Top
open Formalism.L2.G.Model.TS Formalism.GradedWeylDivisibility
end Formalism.L2.G.Model.TS.Top
end
section
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
section F
variable {τ K : Type} [CommRing K]
end F
end Formalism.MainNotions.TestSideCounting
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL psi qf)
open Formalism.L2.G.Model.TS (fockR)
theorem restRep : RestRep := by
  intro K _ _ m hm vec d P hP h
  apply theta_inj_Hd K m hm vec d P hP
  apply Formalism.L2.G.Model.TS.Top.nondegK K (m + 1) (m + 1) le_rfl (nuL m d vec) (nuL_anti m d vec) _ (theta_mem K m hm vec d P hP)
  intro P' hP'
  rw [← Formalism.L2.G.Model.theta_Hd K m hm d vec] at hP'
  obtain ⟨Q, hQ, rfl⟩ := hP'
  rw [fR_symm]
  exact h Q hQ
end Formalism.MainNotions.TestSideCounting
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL psi qf)
open Formalism.L2.G.Model.TS (fockR)
theorem restRep2 : RestRep2 := by
  intro K _ _ m hm vec d f
  have hfinW : FiniteDimensional K ↥(dualWeyl K (m + 1) (m + 1) (nuL m d vec)) := by
    obtain ⟨b, hb, -⟩ := sSBasis K (m + 1) (m + 1) (nuL m d vec)
    have : Finite ↥(ssIdx (m + 1) (m + 1) (nuL m d vec)) := (sSIdxFinite (m + 1) (m + 1) (nuL m d vec)).to_subtype
    rw [← hb.2.1]
    exact FiniteDimensional.span_of_finite K (Set.finite_range b)
  let φ : VV K m d →ₗ[K] ↥(dualWeyl K (m + 1) (m + 1) (nuL m d vec)) :=
    LinearMap.codRestrict _ (thV K m vec d) (fun P => theta_mem K m hm vec d P.1 ((mem_Hd_iff _).2 P.2))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    apply Subtype.ext
    apply theta_inj_Hd K m hm vec d P.1 ((mem_Hd_iff _).2 P.2)
    exact congrArg Subtype.val hP
  have hfinV : FiniteDimensional K (VV K m d) := FiniteDimensional.of_injective φ hφ
  have hinj : Function.Injective (cForm K m vec d 1 1) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    apply uniqV restRep hm vec d P
    intro Q
    have h2 : cForm K m vec d 1 1 P Q = 0 := by rw [hP]; rfl
    rw [cForm_apply, mul_one, mul_one] at h2
    exact h2
  have hsurj : Function.Surjective (cForm K m vec d 1 1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, fun Q => ?_⟩
  rw [← hP, cForm_apply, mul_one, mul_one]
end Formalism.MainNotions.TestSideCounting
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
theorem solution (hOB : OpBound) (hT : RestTheta) (hW : RestWt) : OnePos := by
  exact onePos_of hOB restAdj restStab hT hW restRep restRep2
