-- Prove2me | Theorems.hex_00.hex_33.Thm_GlobalTheory_BiextInhab_integralW_expMv
-- name    : GlobalTheory.BiextInhab.integralW_expMv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:30:46.780878+00:00
-- url     : https://prove2.me/theorems/003394fc-b9c6-5a51-9428-5c0e7bb57d04
-- title:
--   Biext Inhab: integral W exp Mv
-- statement:
--   The Biext Inhab construction uses the integral W exp Mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L396-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L396-L404

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}

theorem GlobalTheory.BiextInhab.integralW_expMv {κ : Type} {G : MvPowerSeries κ ℂ_[l]} (hG : G ∈ serW l κ) :
    IntegralW (expMv ((l : MvPowerSeries κ ℂ_[l]) * G)) := by sorry
