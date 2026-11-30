-- Prove2me | Theorems.hex_2c.hex_b6.Thm_GlobalTheory_BiextInhab_rescale_laK
-- name    : GlobalTheory.BiextInhab.rescale_laK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:23.84264+00:00
-- url     : https://prove2.me/theorems/2cb6cb12-ed48-5b0f-98a9-3e6e72452bf3
-- title:
--   Biext Inhab: rescale la K
-- statement:
--   The Biext Inhab construction uses the rescale la K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L131-L149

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

theorem GlobalTheory.BiextInhab.rescale_laK (hl : l.Prime) (w : ZMod d → K) (hw : ∀ s, w (s - 2) ^ (l ^ 2) = w s) (j : ZMod d) :
    rescale w (laK K l d j) = w j • laK K l d j := by sorry
