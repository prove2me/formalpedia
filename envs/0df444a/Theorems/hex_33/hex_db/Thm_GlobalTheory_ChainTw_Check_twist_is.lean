-- Prove2me | Theorems.hex_33.hex_db.Thm_GlobalTheory_ChainTw_Check_twist_is
-- name    : GlobalTheory.ChainTw.Check.twist_is
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:47:21.954206+00:00
-- url     : https://prove2.me/theorems/33db532d-76d4-5baf-8309-8ae663a05e6d
-- title:
--   Check: twist is
-- statement:
--   The Check construction uses the twist is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsStageTrivialTwist.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsStageTrivialTwist.lean#L61-L82

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_bf.hex_98.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStageTrivialTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical

theorem GlobalTheory.ChainTw.Check.twist_is {c : Com D} (hc : c.Is) {Q : Finset (Pl D.host.E)} (hQ : Q ⊆ c.Pg) {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    (hξ : ∀ PP ∈ Q, ξ PP ≠ 1) (hχ : ∀ j : Fin D.R.m, ∀ PP ∈ Q, c.chi ((j : ℕ) + 1) PP = (ξ PP)⁻¹) :
    (⟨c.Pg \ Q, Q, c.chi, ξ⟩ : Twist D).Is (comQ c Q ξ) := by sorry
