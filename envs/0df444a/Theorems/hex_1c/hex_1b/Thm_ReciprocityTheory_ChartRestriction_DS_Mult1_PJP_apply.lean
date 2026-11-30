-- Prove2me | Theorems.hex_1c.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_PJP_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.PJP_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:51:30.835598+00:00
-- url     : https://prove2.me/theorems/1c1b57b9-0f66-4fdc-a023-7e88eb7a8a4d
-- title:
--   Mult1: PJP apply
-- statement:
--   The Mult1 construction uses the PJP apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L81-L89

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.PJP_apply (k r : ℕ) (i j : Fin (2 * r + k + 1)) :
    (PG k r * Matrix.diagonal (eG k r) * PG k r) i j =
      (if i = j then dG k r i * dG k r i * eG k r i + cG k r i * cG k r i * eG k r (Fin.rev i) else 0) +
      (if j = Fin.rev i then cG k r i * (dG k r i * eG k r i + eG k r (Fin.rev i) * dG k r (Fin.rev i)) else 0) := by sorry
