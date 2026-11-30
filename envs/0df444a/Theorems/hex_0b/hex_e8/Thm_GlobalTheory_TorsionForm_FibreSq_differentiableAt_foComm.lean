-- Prove2me | Theorems.hex_0b.hex_e8.Thm_GlobalTheory_TorsionForm_FibreSq_differentiableAt_foComm
-- name    : GlobalTheory.TorsionForm.FibreSq.differentiableAt_foComm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:38.873375+00:00
-- url     : https://prove2.me/theorems/0be8f75f-50ae-5640-beac-3271a7868e5a
-- title:
--   Fibre Sq: differentiable At fo Comm
-- statement:
--   The Fibre Sq construction uses the differentiable At fo Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean#L51-L57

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
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}

theorem GlobalTheory.TorsionForm.FibreSq.differentiableAt_foComm (c : K → V → ℂ) (ε : K → Ext m →L[ℂ] Ext m) (v : K → V → V)
    (ρ : V → ℂ) (s : V → Ext m) (P : V) (hρ : DifferentiableAt ℝ (fderiv ℝ ρ) P)
    (hs : DifferentiableAt ℝ s P) (hc : ∀ k, DifferentiableAt ℝ (c k) P)
    (hv : ∀ k, DifferentiableAt ℝ (v k) P) :
    DifferentiableAt ℝ (fun Q => foComm c ε v ρ Q (s Q)) P := by sorry
