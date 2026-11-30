-- Prove2me | Theorems.hex_31.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BetaInfA_ccle_five_four
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BetaInfA.ccle_five_four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:43:41.09861+00:00
-- url     : https://prove2.me/theorems/318c9952-b20a-5738-b33e-c104fe502ba2
-- title:
--   Beta Inf A: ccle five four
-- statement:
--   The Beta Inf A construction uses the ccle five four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBetaInfA.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBetaInfA.lean#L17-L23

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_e3.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBetaInfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BetaInfA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BetaInfA.ccle_five_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ℝ} {F : Mat k r → E} {c : ℝ}
    (h : CCle A 5 F c) : CCle A 4 F c := by sorry
