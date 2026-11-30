-- Prove2me | Theorems.hex_1a.hex_71.Thm_GlobalTheory_UnitarySwap_refl_apply
-- name    : GlobalTheory.UnitarySwap.refl_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T15:46:12.23181+00:00
-- url     : https://prove2.me/theorems/1a714d7d-9564-48f2-98c8-011dafbd45e8
-- title:
--   Unitary Swap: refl apply
-- statement:
--   The Unitary Swap construction uses the refl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvMemDoubleCosetAndComm.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvMemDoubleCosetAndComm.lean#L95-L96

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_53.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTail
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnitarySwap
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {V : Type} [AddCommGroup V] [Module L V] {σ : L →+* L}
variable {B : V →ₛₗ[σ] V →ₗ[L] L} {W : Submodule L V} {Λ : Set V}

theorem GlobalTheory.UnitarySwap.refl_apply (w : V) (μ : L) (v : V) : refl B w μ v = v - (μ⁻¹ * B w v) • w := by sorry
