-- Prove2me | Theorems.hex_0e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoA_levi_eq
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA.levi_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:11.257093+00:00
-- url     : https://prove2.me/theorems/0e34663d-442e-4f70-a0d8-b0fe94e3fa9f
-- title:
--   Onto A: levi eq
-- statement:
--   The Onto A construction uses the levi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfA.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfA.lean#L90-L97

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA.levi_eq (hU : IsOpen U) [Nonempty U] (ph : V n → ℝ) (x : U) (ξ : Fin n → ℂ) :
    Levi n (Subtype.val : U → V n) (fun y => ph y.1) x ξ =
      leviV n (fun w => (ph w : ℂ)) x.1 ξ := by sorry
