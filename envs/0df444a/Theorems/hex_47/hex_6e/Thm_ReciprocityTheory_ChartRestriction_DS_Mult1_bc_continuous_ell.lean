-- Prove2me | Theorems.hex_47.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_continuous_ell
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.bc_continuous_ell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:35.831002+00:00
-- url     : https://prove2.me/theorems/476ec05f-321b-5ec7-aac2-1b0c013a785f
-- title:
--   Mult1: bc continuous ell
-- statement:
--   The Mult1 construction uses the bc continuous ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConv.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConv.lean#L13-L16

import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.bc_continuous_ell (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Continuous (ell k r z) := by sorry
