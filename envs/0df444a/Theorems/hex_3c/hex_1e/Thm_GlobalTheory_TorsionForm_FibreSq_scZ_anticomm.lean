-- Prove2me | Theorems.hex_3c.hex_1e.Thm_GlobalTheory_TorsionForm_FibreSq_scZ_anticomm
-- name    : GlobalTheory.TorsionForm.FibreSq.scZ_anticomm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:35.925175+00:00
-- url     : https://prove2.me/theorems/3c1ee380-1bbd-5731-afe0-c49115442e11
-- title:
--   Fibre Sq: sc Z anticomm
-- statement:
--   The Fibre Sq construction uses the sc Z anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L252-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L252-L267

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.FibreSq.scZ_anticomm (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (P : Pt E g) (k : Fin n × Bool × Bool) (w : Ext (n + n + g)) :
    scZ τ h β u P (scE n g (.inl k) w) = -scE n g (.inl k) (scZ τ h β u P w) := by sorry
