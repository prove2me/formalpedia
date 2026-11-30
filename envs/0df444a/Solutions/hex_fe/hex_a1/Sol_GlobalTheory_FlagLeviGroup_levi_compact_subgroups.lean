-- Prove2me | solution 1 for GlobalTheory.FlagLeviGroup.levi_compact_subgroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:37.791112+00:00
-- url     : https://prove2.me/submissions/8b1448ff-9162-4fdd-99d3-421c83d2a94b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_FlagLeviGroup_isClosed_flagM
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_FlagLeviGroup_isClosed_maxK
import Theorems.hex_c7.hex_a5.Thm_GlobalTheory_FlagLeviGroup_conj_mem_flagN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.FlagLeviGroup
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)),
    (∃ M : Subgroup (Formalism.REAL.UJ ε), (M : Set (Formalism.REAL.UJ ε)) = flagM ε W) ∧ IsClosed (flagM ε W) ∧
    (∃ K : Subgroup (Formalism.REAL.UJ ε), (K : Set (Formalism.REAL.UJ ε)) = maxK ε) ∧ IsClosed (maxK ε) ∧
    ∀ m ∈ flagM ε W, ∀ u ∈ flagN ε W, m * u * m⁻¹ ∈ flagN ε W :=
  fun _ ε _ W => ⟨⟨leviSub ε W, rfl⟩, isClosed_flagM W, ⟨compactSub ε, rfl⟩, isClosed_maxK,
    fun _ hm _ hu => conj_mem_flagN W hm hu⟩
end GlobalTheory.FlagLeviGroup
