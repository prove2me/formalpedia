-- Prove2me | Theorems.hex_12.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_orbit_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.orbit_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:55:13.290493+00:00
-- url     : https://prove2.me/theorems/12390846-0ca1-566a-994c-6687b466feef
-- title:
--   Top H: orbit bound
-- statement:
--   The Top H construction uses the orbit bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L88-L102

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.orbit_bound (X : SigData k r) (ha0 : 0 ≤ X.a) {x y : Mat k r} (hx : x ∈ GV k r) (hy : y ∈ GV k r) :
    ‖⟪X.σ y X.w, X.σ x X.w⟫_ℂ‖ ≤ X.Cw * ((KH k r ^ 2 * gN x) ^ X.a * gN y ^ (-X.a)) := by sorry
