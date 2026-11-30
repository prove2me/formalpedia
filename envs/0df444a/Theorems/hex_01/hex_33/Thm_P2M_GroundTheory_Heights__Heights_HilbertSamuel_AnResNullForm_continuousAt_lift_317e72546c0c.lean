-- Prove2me | Theorems.hex_01.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_continuousAt_lift_317e72546c0c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_continuousAt_lift_317e72546c0c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:21.892379+00:00
-- url     : https://prove2.me/theorems/0133a81f-113b-58b2-9b9d-dc2878e0bc08
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form continuous At lift 317e72546c0c: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form continuous At lift 317e72546c0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form continuous At lift 317e72546c0c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form continuous At lift 317e72546c0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L71-L82

import Mathlib
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_88.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResNullForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology Set
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_continuousAt_lift_317e72546c0c (R : AnRes P J e) (x y : R.X) (hy : y ∈ R.U x) : ContinuousAt (R.lift x) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResNullForm».«continuousAt_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_continuousAt_lift_317e72546c0c
