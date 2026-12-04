-- Prove2me | solution 2 for GlobalTheory.T.highestWeightAt_conjugate_embedding_rev_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:09:16.526632+00:00
-- url     : https://prove2.me/submissions/c0bad5b2-0ca1-4fb6-9984-d1e11570920f

import Mathlib
import Definitions.hex_b8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNeg
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNegStatement
import Theorems.hex_54.hex_65.Thm_GlobalTheory_hwAt_conj_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : Formalism.L2.NG.AlgWt L n) (τ : L →+* ℂ) (lam' : Fin n → ℤ), a.HWAt (ComplexEmbedding.conjugate τ) lam' → a.HWAt τ (fun i => -lam' (Fin.rev i)) := by
  first | exact @GlobalTheory.hwAt_conj_swap | exact GlobalTheory.hwAt_conj_swap | (intros; apply GlobalTheory.hwAt_conj_swap <;> assumption)
end _root_.GlobalTheory.T
