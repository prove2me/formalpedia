-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lines.exists_principal_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:04.49918+00:00
-- url     : https://prove2.me/submissions/1ad1c225-6057-4c85-b183-0b83e23e5500

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Theorems.hex_ab.hex_8a.Thm_GlobalTheory_CompanionTheory_Lines_principal_of_root
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_UnRep_exists_pow_eq_span_singleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lines
namespace GlobalTheory.CompanionTheory.Lines
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)),
    I ≠ ⊥ → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (y : 𝓞 K'),
      y ≠ 0 ∧ y ∈ I.map (algebraMap (𝓞 K) (𝓞 K')) ∧
        |((Algebra.norm ℚ (y : K') : ℚ) : ℝ)| = (I.absNorm : ℝ) ^ Module.finrank K K' := by
  intro K _ _ I hI
  obtain ⟨h, c, hh, hc⟩ := GlobalTheory.UnRep.exists_pow_eq_span_singleton K I hI
  let p : Polynomial K := Polynomial.X ^ h - Polynomial.C (c : K)
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hh)]
    exact_mod_cast hh
  haveI : FiniteDimensional ℚ p.SplittingField := FiniteDimensional.trans ℚ K p.SplittingField
  haveI : NumberField p.SplittingField := NumberField.mk
  obtain ⟨z, hz⟩ := (Polynomial.SplittingField.splits p).exists_eval_eq_zero
    (by rwa [Polynomial.degree_map])
  have hz' : z ^ h = algebraMap K p.SplittingField (c : K) := by
    simpa [p, sub_eq_zero] using hz
  obtain ⟨y, h1, h2, h3⟩ := principal_of_root K p.SplittingField I hI h hh c hc z hz'
  exact ⟨p.SplittingField, inferInstance, inferInstance, inferInstance, y, h1, h2, h3⟩
end GlobalTheory.CompanionTheory.Lines
