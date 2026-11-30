-- Prove2me | solution 1 for GlobalTheory.FiniteAmple.mem_image_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:09.356847+00:00
-- url     : https://prove2.me/submissions/bc4024e2-20b1-4260-a4d9-0122b492748d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteAmple
open Polynomial CategoryTheory
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
namespace GlobalTheory.FiniteAmple
theorem _root_.solution (φ : A →+* B) (h : FinFree φ) (b : B) (p : PrimeSpectrum A) :
    p ∈ PrimeSpectrum.comap φ '' PrimeSpectrum.basicOpen b ↔
      ∃ k, 1 ≤ k ∧ (revChar φ h b).coeff k ∉ p.asIdeal := by
  let := φ.toAlgebra
  have : Module.Finite A B := h.1
  have : Module.Free A B := h.2
  have : Nontrivial A := p.nontrivial
  refine (PrimeSpectrum.mem_image_comap_basicOpen b p).trans ?_
  rw [isNilpotent_tensor_residueField_iff]
  change _ ↔ ∃ k, 1 ≤ k ∧ (Algebra.lmul A B b).charpoly.reverse.coeff k ∉ p.asIdeal
  simp only [coeff_reverse, LinearMap.charpoly_natDegree, not_forall]
  constructor
  · rintro ⟨i, hi, H⟩
    refine ⟨Module.finrank A B - i, by omega, ?_⟩
    rwa [revAt_le (by omega), Nat.sub_sub_self hi.le]
  · rintro ⟨k, hk, H⟩
    by_cases hle : k ≤ Module.finrank A B
    · rw [revAt_le hle] at H
      exact ⟨_, by omega, H⟩
    · rw [revAt_eq_self_of_lt (not_le.1 hle), coeff_eq_zero_of_natDegree_lt
        (by rw [LinearMap.charpoly_natDegree]; exact not_le.1 hle)] at H
      exact (H (zero_mem _)).elim
end GlobalTheory.FiniteAmple
