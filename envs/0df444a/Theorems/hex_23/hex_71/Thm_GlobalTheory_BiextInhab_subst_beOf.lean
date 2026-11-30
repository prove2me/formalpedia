-- Prove2me | Theorems.hex_23.hex_71.Thm_GlobalTheory_BiextInhab_subst_beOf
-- name    : GlobalTheory.BiextInhab.subst_beOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:43.246239+00:00
-- url     : https://prove2.me/theorems/23711f8e-2243-5b2a-bea3-f24c1228147e
-- title:
--   Biext Inhab: subst be Of
-- statement:
--   The Biext Inhab construction uses the subst be Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L477-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L477-L488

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
variable [NeZero d]

theorem GlobalTheory.BiextInhab.subst_beOf {h : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]} (hh : IsInv l h) (M : ℕ) (a b : ZMod d → ℕ)
    (ha : ∀ s, a (s - 2) = a s) (hb : ∀ s, b (s - 2) = b s) {Z : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]}
    (hZ : ∀ s, Z s = a s • laAt (fun r => (false, r)) s + b s • laAt (fun r => (true, r)) s) :
    ∃ G ∈ serW l (Bool × ZMod d), subst Z (beOf M h) = (l : MvPowerSeries (Bool × ZMod d) ℂ_[l]) * G := by sorry
