-- Prove2me | Theorems.hex_17.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_gap
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MFix.gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:05:58.691902+00:00
-- url     : https://prove2.me/theorems/17531855-bd2e-5c09-9062-e586d8d4c135
-- title:
--   MFix: gap
-- statement:
--   The MFix construction uses the gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/PhiIntegrable.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/PhiIntegrable.lean#L30-L37

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MFix.gap (hk : 1 ≤ k) (X : SigData k r) (ha : aM k r ≤ X.a) : AS k r + 1 ≤ min X.a X.a - AG k r - 1 := by sorry
