-- Prove2me | Theorems.hex_46.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isPsh_potOf_620c1385c47d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isPsh_potOf_620c1385c47d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:57.069835+00:00
-- url     : https://prove2.me/theorems/46075d78-9f06-5293-a461-8547e50fbfd0
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step is Psh pot Of 620c1385c47d: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step is Psh pot Of 620c1385c47d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step is Psh pot Of 620c1385c47d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step is Psh pot Of 620c1385c47d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesStep.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesStep.lean#L66-L79

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesStep
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isPsh_potOf_620c1385c47d {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) {A : HermLine ι}
    (hA : IsSemipositiveH P A) : IsPsh R.A (potOf R A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesStep».«isPsh_potOf» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isPsh_potOf_620c1385c47d
