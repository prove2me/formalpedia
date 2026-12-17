-- Prove2me | Theorems.hex_08.hex_76.Thm_GlobalTheory_EigenDivide_exists_dual_coeff
-- name    : GlobalTheory.EigenDivide.exists_dual_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:49:49.990599+00:00
-- url     : https://prove2.me/theorems/0876e00f-b676-52d3-8203-297c7cc0df81
-- title:
--   Eigen Divide: exists dual coeff
-- statement:
--   The Eigen Divide construction uses the exists dual coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorIntegralCompletion.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorIntegralCompletion.lean#L9-L59

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_ba.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Classical
open GlobalTheory GlobalTheory.EigenDivide

theorem GlobalTheory.EigenDivide.exists_dual_coeff {E : Type} [Field E] [NumberField E] {N : ℕ}
    (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) :
    ∃ l : Fin N → Fin N → 𝓞 E,
      (∀ i m, ∑ j, ρ (l j i) m j = (1 : Matrix (Fin N) (Fin N) ℤ) m i) ∧
      ∀ a j i, ∑ i', ((ρ a i' i : ℤ) : 𝓞 E) * l j i' = a * l j i := by sorry
