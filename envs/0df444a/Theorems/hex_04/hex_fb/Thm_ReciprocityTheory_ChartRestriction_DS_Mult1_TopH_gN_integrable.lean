-- Prove2me | Theorems.hex_04.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_integrable
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gN_integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:04:58.075681+00:00
-- url     : https://prove2.me/theorems/04fb6f62-6535-5acd-9d27-539fb75793f5
-- title:
--   Top H: g N integrable
-- statement:
--   The Top H construction uses the g N integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L80-L86

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gN_integrable (D : RealPlaceData k r Wp Wp) (hGN : GNIntSharp) {A : ℝ} (hA : AB k r ≤ A) :
    Integrable (fun y : Mt k r => gN (Matrix.of y) ^ (-A)) D.μG := by sorry
