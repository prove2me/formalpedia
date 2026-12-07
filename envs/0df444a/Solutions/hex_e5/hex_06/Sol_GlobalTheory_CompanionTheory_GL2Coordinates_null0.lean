-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.null0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:20.869756+00:00
-- url     : https://prove2.me/submissions/246f6034-dd5b-4cf1-aa1d-b45e8ccce521

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_46.hex_b3.Thm_GroundTheory_LocalField_addHaar_smul
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable (ν : Measure F) [ν.IsAddHaarMeasure]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution : ν {0} = 0 := by
  obtain ⟨c, hc, hcn⟩ := exists_ord_eq F 1
  have h := addHaar_smul ν hc ({0} : Set F)
  rw [Set.smul_set_singleton, smul_zero] at h
  have hm : modulus c ≠ 1 := by
    intro h1
    have := (modulus_eq_one_iff.1 h1).2
    omega
  have ht : ν {0} ≠ ∞ := isCompact_singleton.measure_lt_top.ne
  by_contra h0
  have := (ENNReal.mul_eq_right h0 ht).1 h.symm
  exact hm (by exact_mod_cast this)
end GlobalTheory.CompanionTheory.GL2Coordinates
