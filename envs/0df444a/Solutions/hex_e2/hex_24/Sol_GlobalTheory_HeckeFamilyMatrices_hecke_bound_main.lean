-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.hecke_bound_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:34:56.005868+00:00
-- url     : https://prove2.me/submissions/0b667f13-25b1-4e80-8e04-48e5942a2d35

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeBoundMain
import Theorems.hex_49.hex_46.Thm_GlobalTheory_HeckeFamilyMatrices_hecke_bound_ne
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ∀ (k : ℕ) (g : UpperTheory.V.Af.Newform k) (q : ℕ), 3 ≤ k → q.Prime → ¬ q ∣ g.M →
    ‖g.a q‖ ≤ (q : ℝ) ^ ((k : ℝ) / 2) + (q : ℝ) ^ ((k : ℝ) / 2 - 1) ∧ g.a q ≠ 1 + (q : ℂ) ^ (k - 1) :=
  fun k g q hk hq hqM => hecke_bound_ne k g q hk hq hqM
end GlobalTheory.HeckeFamilyMatrices
