-- Prove2me | Theorems.hex_17.hex_67.Thm_GlobalTheory_HWL_conv_expansion
-- name    : GlobalTheory.HWL.conv_expansion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:16:15.417292+00:00
-- url     : https://prove2.me/theorems/17676a3e-42e7-584d-9865-79cb9f0a78d3
-- title:
--   HWL: conv expansion
-- statement:
--   The HWL construction uses the conv expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L337-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L337-L362

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}

theorem GlobalTheory.HWL.conv_expansion (l : ℕ) [Fact l.Prime] (LL : FinExt l) (ζ : ↥LL.1) (hζ : ‖((ζ : Om l)) - 1‖ < 1) :
    (∀ a : PowerSeries ↥LL.1, Conv a → ∃! e, IsExp ζ a e) ∧
    (∀ a b e f : PowerSeries ↥LL.1, Conv a → Conv b → IsExp ζ a e → IsExp ζ b f →
      Conv (a + b) ∧ Conv (a * b) ∧ IsExp ζ (a + b) (e + f) ∧ IsExp ζ (a * b) (e * f)) ∧
    (∀ a : PowerSeries ↥(OL LL), Conv (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) a)) ∧
    Conv (logS LL) ∧ ((∃ j : ℕ, ζ ^ l ^ j = 1) → IsExp ζ (logS LL) PowerSeries.X) := by sorry
