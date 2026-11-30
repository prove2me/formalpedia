-- Prove2me | Theorems.hex_13.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_cG_rev
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.cG_rev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:18.878991+00:00
-- url     : https://prove2.me/theorems/13fc3ef7-95f8-5fd7-833f-81fffc03a031
-- title:
--   Mult1: c G rev
-- statement:
--   The Mult1 construction uses the c G rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L76-L79

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.cG_rev (k r : ℕ) (i : Fin (2 * r + k + 1)) : cG k r (Fin.rev i) = cG k r i := by sorry
