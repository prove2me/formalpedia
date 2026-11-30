-- Prove2me | Theorems.hex_2a.hex_6e.Thm_GlobalTheory_Mom_prCloud_add_prNode
-- name    : GlobalTheory.Mom.prCloud_add_prNode
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:43.538141+00:00
-- url     : https://prove2.me/theorems/2a6ee382-0578-5c63-9437-3239e011e910
-- title:
--   Mom: pr Cloud add pr Node
-- statement:
--   The Mom construction uses the pr Cloud add pr Node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L88-L91

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
variable (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (μ : Fin (2 * r + k + 1) → ℝ)
  (ι : ∀ I : Idx k r 1, (R (μ + wtI true I)).H → Idx k r 1 → (R μ).H)
  (p : ∀ I : Idx k r 1, (Idx k r 1 → (R μ).H) → (R (μ + wtI true I)).H)
variable {R μ ι p}

theorem GlobalTheory.Mom.prCloud_add_prNode {P : Mat k r} (hT : IsTensDec R true P 1 μ ι p) {x : Idx k r 1 → (R μ).H}
    (hx : (R μ).SmT x) : prCloud R μ ι p x + prNode R μ ι p x = x := by sorry
