-- Prove2me | Theorems.hex_02.hex_80.Thm_GlobalTheory_SWQ_FZero_liftC_apply
-- name    : GlobalTheory.SWQ.FZero.liftC_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:22:22.861001+00:00
-- url     : https://prove2.me/theorems/0280ccdc-929c-5f89-833d-0f12adcfb7c7
-- title:
--   FZero: lift C apply
-- statement:
--   The FZero construction uses the lift C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L79-L81

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
variable {ψ : AddChar (AF F) ℂ} {a : Fin N → F}

theorem GlobalTheory.SWQ.FZero.liftC_apply (hL : ∀ u, u ∈ Lat F N ↔ ∃ ξ, u = rat ξ) (f : (Fin N → AF F) → ℂ)
    (hf : ∀ ξ u, f (rat ξ + u) = f u) (hc : Continuous f) (u : Fin N → AF F) :
    liftC hL f hf hc (u : Q F N) = f u := by sorry
