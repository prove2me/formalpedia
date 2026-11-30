-- Prove2me | Theorems.hex_07.hex_6c.Thm_GlobalTheory_BiextInhab_IsInv_rescale_eq
-- name    : GlobalTheory.BiextInhab.IsInv.rescale_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:30:17.555728+00:00
-- url     : https://prove2.me/theorems/076c5ed9-696c-504b-89ee-94abba0f5b73
-- title:
--   Is Inv: rescale eq
-- statement:
--   The Is Inv construction uses the rescale eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L177-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L177-L187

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
variable {K : Type} [Field K] {l d : ℕ}
variable [NeZero d]

theorem GlobalTheory.BiextInhab.IsInv.rescale_eq (hl : l.Prime) {h : ZMod d → MvPowerSeries (ZMod d) K} (hh : IsInv l h)
    (w : ZMod d → K) (hw : ∀ s, w (s - 2) ^ (l ^ 2) = w s) (j : ZMod d) :
    rescale w (h j) = w j • h j := by sorry
