-- Prove2me | solution 1 for GlobalTheory.T.exists_transvection_weightVec_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:39:37.699791+00:00
-- url     : https://prove2.me/submissions/8fe68d41-bd27-43a7-8922-5d88fb75b22e

import Mathlib
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_f3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansionStatement
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_transvection_weightVec_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (i j : Fin n), i ≠ j → ∀ (μ : Fin n → ℤ) (v : ι → ℂ), IsWtVec Φ μ v → ∃ (K : ℕ) (w : ℕ → ι → ℂ), w 0 = v ∧ (∀ k : ℕ, IsWtVec Φ (μ + (k : ℤ) • (Pi.single i 1 - Pi.single j 1)) (w k)) ∧ ∀ (s : ℂ) (B : GL (Fin n) ℂ), B.val = transvection i j s → Φ B *ᵥ v = ∑ k ∈ Finset.range (K + 1), s ^ k • w k := by
  first | exact @GlobalTheory.transvection_weightVec_expansion | exact GlobalTheory.transvection_weightVec_expansion | (intros; apply GlobalTheory.transvection_weightVec_expansion <;> assumption)
end _root_.GlobalTheory.T
