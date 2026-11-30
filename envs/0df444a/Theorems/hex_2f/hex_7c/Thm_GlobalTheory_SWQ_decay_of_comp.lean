-- Prove2me | Theorems.hex_2f.hex_7c.Thm_GlobalTheory_SWQ_decay_of_comp
-- name    : GlobalTheory.SWQ.decay_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:50.720704+00:00
-- url     : https://prove2.me/theorems/2f7c01d1-fc93-5221-a667-9c49c6405d10
-- title:
--   SWQ: decay of comp
-- statement:
--   The SWQ construction uses the decay of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L111-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L111-L139

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.decay_of_comp {Φ : (Fin N → AF F) → ℂ} (hΦ : Decay Φ) (f : (Fin N → AF F) → (Fin N → AF F))
    (hf : Continuous f) (m : (Fin N → AF F) → ℂ) (hm : Continuous m) (B : ℝ) (hB : ∀ u, ‖m u‖ ≤ B)
    (hK : ∀ K : Set (Fin N → Af F), IsCompact K →
      ∃ K' : Set (Fin N → Af F), IsCompact K' ∧ ∀ u, fin (f u) ∈ K → fin u ∈ K')
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hsz : ∀ u, sz u ≤ A * sz (f u) + C) :
    Decay fun u => m u * Φ (f u) := by sorry
