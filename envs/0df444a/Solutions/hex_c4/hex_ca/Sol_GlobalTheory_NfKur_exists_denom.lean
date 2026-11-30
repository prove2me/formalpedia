-- Prove2me | solution 1 for GlobalTheory.NfKur.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:39.889382+00:00
-- url     : https://prove2.me/submissions/f2c0f4ff-cec2-4a4b-abab-bb6ebe060705

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_NfKur_primeAt_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.NfKur
theorem _root_.solution (φ : M →+* ℂ_[l]) (x : M) (hx : ‖φ x‖ ≤ 1) :
    ∃ s n : 𝓞 M, ‖φ (s : M)‖ = 1 ∧ (s : M) * x = n := by
  obtain ⟨n, d, h | h⟩ := (⟨primeAt φ, inferInstance, primeAt_ne_bot φ⟩ :
    IsDedekindDomain.HeightOneSpectrum (𝓞 M)).exists_primeCompl_mul_eq_or_mul_eq (K := M) x
  · exact ⟨d, n, (notMem_primeAt φ _).1 d.2, by rw [mul_comm]; exact h⟩
  · refine ⟨n, d, le_antisymm (norm_int_le φ n) ?_, by rw [mul_comm]; exact h⟩
    have h1 : ‖φ x‖ * ‖φ (n : M)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← (notMem_primeAt φ _).1 d.2]
      exact congrArg (fun y => ‖φ y‖) h
    nlinarith [norm_nonneg (φ (n : M)), norm_nonneg (φ x)]
end GlobalTheory.NfKur
