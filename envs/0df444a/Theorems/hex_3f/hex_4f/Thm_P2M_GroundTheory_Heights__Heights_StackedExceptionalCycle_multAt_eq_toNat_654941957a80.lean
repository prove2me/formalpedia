-- Prove2me | Theorems.hex_3f.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_multAt_eq_toNat_654941957a80
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_multAt_eq_toNat_654941957a80
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:14.158574+00:00
-- url     : https://prove2.me/theorems/3f4f6099-43a8-5161-8e9b-01b753f3f8ff
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mult At eq to Nat 654941957a80: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mult At eq to Nat 654941957a80
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mult At eq to Nat 654941957a80 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mult At eq to Nat 654941957a80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L57-L60

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_f6.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Bridge_multAt_eq_toNat_f8855e745589

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {A : Type*} [CommRing A]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_multAt_eq_toNat_654941957a80 {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
    (J W : Ideal (MRing ι)) [hW : W.IsPrime] :
    multAt J W = (ReciprocityTheory.ChartRestriction.G.AI.locLen (MRing ι ⧸ J) ⟨W, hW⟩).toNat := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«multAt_eq_toNat» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_multAt_eq_toNat_654941957a80
