-- Prove2me | Theorems.hex_2d.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_multAt_eq_zero_of_not_le_e0756e31b7aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_multAt_eq_zero_of_not_le_e0756e31b7aa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:08.338935+00:00
-- url     : https://prove2.me/theorems/2d28feab-9c8d-4cff-88c0-3a3d22644f75
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mult At eq zero of not le e0756e31b7aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mult
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mult At eq zero of not le e0756e31b7aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mult At eq zero of not le e0756e31b7aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L55-L60

import Mathlib
import Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Definitions.hex_3a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
variable {K : Type} {ι : K → Type} {τ : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_multAt_eq_zero_of_not_le_e0756e31b7aa {J W : Ideal (MRing ι)} (hW : W.IsPrime) (h : ¬ J ≤ W) : multAt J W = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleCycleAlt».«multAt_eq_zero_of_not_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_multAt_eq_zero_of_not_le_e0756e31b7aa
