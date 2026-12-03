-- Prove2me | solution 1 for GlobalTheory.cubeComplex_polyGrading_finite_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:27:50.403022+00:00
-- url     : https://prove2.me/submissions/bed95c55-3e44-4c95-8e89-f38cccbc9738

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexExactAtOfMonomialBasis
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TopClassSurjective
import Definitions.hex_5e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMonomialBasisCechCubePolynomialGradingStatement
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexPolyGradingFiniteExact
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_finite_neg_sum_eq
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_T_exists_monomial_basis_cechCube_polynomialGrading
import Theorems.hex_75.hex_b9.Thm_GlobalTheory_cubeComplex_exactAt_of_monomialBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] (n : ℤ), (∀ p, Module.Finite R ((cubeComplex (grCube ι (polyGrading ι R) n)).homology p)) ∧ (1 ≤ n → ∀ p, (cubeComplex (grCube ι (polyGrading ι R) n)).ExactAt p) := by
  intro ι _ _ R _ n
  obtain ⟨b, hb⟩ := GlobalTheory.T.exists_monomial_basis_cechCube_polynomialGrading ι R n
  have h1 := GlobalTheory.cubeComplex_exactAt_of_monomialBasis ι R _ _ _ b hb
  have h2 := GlobalTheory.CubeTop.main ι R _ _ _ b hb
  refine ⟨fun p => ?_, fun hn p => ?_⟩
  · by_cases hp : p = Fintype.card ι
    · subst hp
      exact h2.2 (finite_neg_sum_eq ι n)
    · have := ModuleCat.subsingleton_of_isZero
        ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h1 p hp))
      infer_instance
  · by_cases hp : p = Fintype.card ι
    · subst hp
      refine h2.1 ?_
      rintro ⟨a, ha⟩ h
      have h' : ∀ i, a i < 0 := fun i => Finset.filter_eq_self.1 h i (Finset.mem_univ i)
      have : ∑ i, a i ≤ 0 := Finset.sum_nonpos fun j _ => (h' j).le
      omega
    · exact h1 p hp
end GlobalTheory
