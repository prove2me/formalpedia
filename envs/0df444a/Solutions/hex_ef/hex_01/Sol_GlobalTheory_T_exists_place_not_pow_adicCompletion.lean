-- Prove2me | solution 1 for GlobalTheory.T.exists_place_not_pow_adicCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:29.879346+00:00
-- url     : https://prove2.me/submissions/fbdd9381-c36e-4659-b520-a632d9f4a5b3

import Mathlib
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlaceNotPowAdicCompletion
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlaceNotPowAdicCompletionStatement
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_CNorm_exists_not_mem_not_pow_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ u : F) (S₀ : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → u ≠ 0 → (∀ r : F, r ^ p ≠ u) → ∃ v, v ∉ S₀ ∧ ∀ r : v.adicCompletion F, r ^ p ≠ algebraMap F (v.adicCompletion F) u := by
  first | exact @GlobalTheory.CNorm.exists_not_mem_not_pow_completion | exact GlobalTheory.CNorm.exists_not_mem_not_pow_completion | (intros; apply GlobalTheory.CNorm.exists_not_mem_not_pow_completion <;> assumption)
end _root_.GlobalTheory.T
