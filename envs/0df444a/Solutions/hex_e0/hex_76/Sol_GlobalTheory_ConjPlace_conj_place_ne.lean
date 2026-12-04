-- Prove2me | solution 1 for GlobalTheory.ConjPlace.conj_place_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:39:39.807554+00:00
-- url     : https://prove2.me/submissions/39c28b32-8f81-4296-b03e-d15b60cc02a5

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_a2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplit
import Theorems.hex_b6.hex_fc.Thm_GlobalTheory_ConjPlace_exists_small_not_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_6e.hex_71.Thm_Formalism_L2_Ker_sqrtInK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.ConjPlace
namespace GlobalTheory.ConjPlace
theorem _root_.solution : ∀ (D : D7) (q : ℕ) [Fact q.Prime], q ≠ 2 → jacobiSym (-(D.host.d : ℤ)) q = 1 →
    ∀ ι : ℂ ≃+* ℂ_[q], ∃ y : 𝓞 D.host.K, ‖ι (D.host.φ₀ ((y : D.host.K) : D.host.E))‖ < 1 ∧
      1 ≤ ‖ι (D.host.φ₀ (D.host.conj ((y : D.host.K) : D.host.E)))‖ := by
  intro D q _ hq2 hj ι
  obtain ⟨s, h1, h2⟩ := sqrtInK D
  exact exists_small_not_conj D.host.K D.host.φ₀ D.host.conj D.host.d q hq2 hj ι s h1 h2
end GlobalTheory.ConjPlace
