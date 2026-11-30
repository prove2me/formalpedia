-- Prove2me | Theorems.hex_0f.hex_3a.Thm_GlobalTheory_BiextInhab_dvd_pow_sub_expand
-- name    : GlobalTheory.BiextInhab.dvd_pow_sub_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:30:18.248229+00:00
-- url     : https://prove2.me/theorems/0f3a6d7e-7307-5397-81df-b84a57bf4cfb
-- title:
--   Biext Inhab: dvd pow sub expand
-- statement:
--   The Biext Inhab construction uses the dvd pow sub expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L204-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L204-L224

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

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
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}

theorem GlobalTheory.BiextInhab.dvd_pow_sub_expand (B : MvPowerSeries τ ℤ_[l]) :
    (l : MvPowerSeries τ ℤ_[l]) ∣ B ^ (l ^ 2) - expand (l ^ 2) (pow_ne_zero 2 hl.out.ne_zero) B := by sorry
