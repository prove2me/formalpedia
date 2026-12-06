-- Prove2me | solution 2 for GlobalTheory.T.conjugate_embeddings_induce_different_primes_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:47.509434+00:00
-- url     : https://prove2.me/submissions/dc3b1f6f-e130-460f-8404-aeeb018522bd

import Mathlib
import Definitions.hex_a2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplit
import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_4e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplitStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_e0.hex_76.Thm_GlobalTheory_ConjPlace_conj_place_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (q : ℕ) [Fact q.Prime], q ≠ 2 → jacobiSym (-(D.host.d : ℤ)) q = 1 → ∀ ι : ℂ ≃+* ℂ_[q], ∃ y : 𝓞 D.host.K, ‖ι (D.host.φ₀ ((y : D.host.K) : D.host.E))‖ < 1 ∧ 1 ≤ ‖ι (D.host.φ₀ (D.host.conj ((y : D.host.K) : D.host.E)))‖ := by
  first | exact @GlobalTheory.ConjPlace.conj_place_ne | exact GlobalTheory.ConjPlace.conj_place_ne | (intros; apply GlobalTheory.ConjPlace.conj_place_ne <;> assumption)
end _root_.GlobalTheory.T
