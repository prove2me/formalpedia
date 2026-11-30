-- Prove2me | solution 1 for GlobalTheory.ringOfIntegers_ringHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:49.093959+00:00
-- url     : https://prove2.me/submissions/7a54d604-0094-4cf5-a101-4fca5b18611b

import Mathlib
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogNormEmbeddingsRingHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (σ : 𝓞 E →+* 𝓞 K) : Function.Injective σ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
  rw [eq_bot_iff]
  intro n hn
  rw [Ideal.mem_comap, RingHom.mem_ker] at hn
  simpa using hn
end GlobalTheory
