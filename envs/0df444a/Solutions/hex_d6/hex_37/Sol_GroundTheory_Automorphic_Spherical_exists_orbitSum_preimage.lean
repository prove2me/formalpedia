-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_orbitSum_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:46.484165+00:00
-- url     : https://prove2.me/submissions/917825fa-213e-4732-8cbd-daa47222de61

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_b3.hex_5b.Thm_GroundTheory_Automorphic_Spherical_coeff_satake_ne_zero_of_maximal
import Theorems.hex_81.hex_07.Thm_GroundTheory_Automorphic_Spherical_exists_maximal
import Theorems.hex_c3.hex_2a.Thm_GroundTheory_Automorphic_Spherical_exists_apply_ne_zero
import Theorems.hex_c2.hex_7f.Thm_GroundTheory_Automorphic_Spherical_apply_eq_apply_cartanType
import Theorems.hex_99.hex_26.Thm_GroundTheory_Automorphic_Spherical_cartanType_spec
import Theorems.hex_27.hex_52.Thm_GroundTheory_Automorphic_Spherical_coeff_satakeTransform
import Theorems.hex_ef.hex_0f.Thm_GroundTheory_Automorphic_Spherical_comp_eq_of_antitone
import Theorems.hex_48.hex_82.Thm_GroundTheory_Automorphic_Spherical_exists_of_coeff_orbitSum_ne_zero
import Theorems.hex_ca.hex_0c.Thm_GroundTheory_Automorphic_Spherical_orbitSum_mem
import Theorems.hex_c1.hex_85.Thm_GroundTheory_Automorphic_Spherical_orbitSum_ne_zero
import Theorems.hex_1a.hex_5e.Thm_GroundTheory_Automorphic_Spherical_symmetricLaurent_le_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ν : Fin n → ℤ} (hν : Cartan.IsDominant ν) :
    ∃ h : SphericalHecke μ (F := F) (n := n), satakeTransform μ h = orbitSum ν ∧
      (∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g) ν) ∧
      (h : HeckeAlgebra μ) (Cartan.diagPow F n ν) ≠ 0 := by
  obtain ⟨h, hh⟩ := (AlgHom.mem_range _).1 (symmetricLaurent_le_range (μ := μ) (orbitSum_mem ν))
  have key : ∀ g₁, (h : HeckeAlgebra μ) g₁ ≠ 0 →
      (∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g₁) (cartanType F n g) →
        cartanType F n g = cartanType F n g₁) → cartanType F n g₁ = ν := by
    intro g₁ h1 hmax
    have hc : (h : HeckeAlgebra μ) (Cartan.diagPow F n (cartanType F n g₁)) ≠ 0 := by
      rwa [← apply_eq_apply_cartanType]
    have hco := coeff_satake_ne_zero_of_maximal hc hmax
    have hco' : (orbitSum ν).coeff (cartanType F n g₁) ≠ 0 := by
      rw [← hh, coeff_satakeTransform]
      exact mul_ne_zero (halfModulus_ne_zero _) hco
    obtain ⟨σ, hσ⟩ := exists_of_coeff_orbitSum_ne_zero hco'
    have ha : Antitone (ν ∘ σ.symm) := by
      rw [hσ]
      exact (cartanType_spec g₁).1
    rw [← hσ]
    exact comp_eq_of_antitone hν σ.symm ha
  refine ⟨h, hh, fun g hg => ?_, ?_⟩
  · obtain ⟨g₁, h1, hd, hmax⟩ := exists_maximal hg
    rw [← key g₁ h1 hmax]
    exact hd
  · have hne : h ≠ 0 := fun h0 => orbitSum_ne_zero ν (by rw [← hh, h0, map_zero])
    obtain ⟨g, hg⟩ := exists_apply_ne_zero hne
    obtain ⟨g₁, h1, -, hmax⟩ := exists_maximal hg
    have := key g₁ h1 hmax
    rwa [apply_eq_apply_cartanType, this] at h1
end GroundTheory.Automorphic.Spherical
