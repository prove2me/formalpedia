-- Prove2me | solution 1 for GlobalTheory.T.ideal_norm_principal_in_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:06.365046+00:00
-- url     : https://prove2.me/submissions/4e97010a-88a1-424d-9f6b-cabbd30b5993

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_7b.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtensionStatement
import Theorems.hex_fe.hex_22.Thm_GlobalTheory_CompanionTheory_Lines_exists_principal_extension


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)), I ≠ ⊥ → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (y : 𝓞 K'), y ≠ 0 ∧ y ∈ I.map (algebraMap (𝓞 K) (𝓞 K')) ∧ |((Algebra.norm ℚ (y : K') : ℚ) : ℝ)| = (I.absNorm : ℝ) ^ Module.finrank K K' := by
  first | exact @GlobalTheory.CompanionTheory.Lines.exists_principal_extension | exact GlobalTheory.CompanionTheory.Lines.exists_principal_extension | (intros; apply GlobalTheory.CompanionTheory.Lines.exists_principal_extension <;> assumption)
end _root_.GlobalTheory.T
