-- Prove2me | Theorems.hex_30.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Targets_multAt_pos_of_mem_divSupp_field_2fb7577410c1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_multAt_pos_of_mem_divSupp_field_2fb7577410c1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:32.885571+00:00
-- url     : https://prove2.me/theorems/3077db38-0cd3-5227-8e12-4f53e660b3d1
-- title:
--   P2 M Ground Theory Heights  Heights Targets mult At pos of mem div Supp field 2fb7577410c1: P2 M Ground Theory Heights  Heights Targets mult At pos of mem div Supp field 2fb7577410c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets mult At pos of mem div Supp field 2fb7577410c1 construction uses the P2 M Ground Theory Heights  Heights Targets mult At pos of mem div Supp field 2fb7577410c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreDivisor.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreDivisor.lean#L16-L35

import Mathlib
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_8d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
import Definitions.hex_dc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreComponent
import Definitions.hex_63.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w

theorem P2M_GroundTheory_Heights__Heights_Targets_multAt_pos_of_mem_divSupp_field_2fb7577410c1 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
    {F : Type*} [Field F] {V W : Ideal (MRingOver F ι)} {f : MRingOver F ι}
    (hW : W ∈ divSupp V f) : 0 < multAt (V ⊔ Ideal.span {f}) W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«multAt_pos_of_mem_divSupp_field» := P2M_GroundTheory_Heights__Heights_Targets_multAt_pos_of_mem_divSupp_field_2fb7577410c1
