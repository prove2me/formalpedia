-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PFTBound.exists_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:54.959021+00:00
-- url     : https://prove2.me/submissions/7d8ea9fb-9698-479d-85d6-76f529d3e2e8

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Definitions.hex_af.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupport
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PFTBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.PFTBound
theorem _root_.solution {s : Set (Matrix (Fin 2) (Fin 2) F)} (hs : IsCompact s) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ A ∈ s, ∀ i j, (modulus (A i j) : ℝ) ≤ R := by
  have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) F =>
      ∑ i, ∑ j, (modulus (A i j) : ℝ)) := by
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact NNReal.continuous_coe.comp (continuous_modulus.comp (continuous_id.matrix_elem i j))
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun A hA i j => ?_⟩
  have h1 : (modulus (A i j) : ℝ) ≤ ∑ j, (modulus (A i j) : ℝ) :=
    Finset.single_le_sum (f := fun j => (modulus (A i j) : ℝ))
      (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, (modulus (A i j) : ℝ) ≤ ∑ i, ∑ j, (modulus (A i j) : ℝ) :=
    Finset.single_le_sum (f := fun i => ∑ j, (modulus (A i j) : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i)
  have h3 := hC A hA
  exact (h1.trans h2).trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (h3.trans (le_max_left _ _))))
end GlobalTheory.CompanionTheory.PFTBound
