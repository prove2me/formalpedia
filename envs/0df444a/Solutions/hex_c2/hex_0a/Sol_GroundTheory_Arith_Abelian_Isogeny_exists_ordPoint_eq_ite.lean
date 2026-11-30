-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.exists_ordPoint_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:37.936516+00:00
-- url     : https://prove2.me/submissions/d9bb49d0-dabd-4561-8ce5-da64452e109d

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_76.hex_47.Thm_GroundTheory_Arith_Abelian_infinite_point
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (S : Finset E.toAffine.Point) :
    ∃ t : E.toAffine.FunctionField, t ≠ 0 ∧
      ∀ T ∈ S, ordPoint E T t = if T = 0 then 1 else 0 := by
  have := infinite_point E
  obtain ⟨B, hB⟩ := Infinite.exists_notMem_finset S
  obtain ⟨C, hC⟩ := Infinite.exists_notMem_finset (S ∪ S.image (· - B))
  have hC1 : C ∉ S := fun h => hC (Finset.mem_union_left _ h)
  have hC2 : B + C ∉ S := fun h => hC (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨B + C, h, by abel⟩))
  set D : CurveDivisor E := Finsupp.single 0 1 + Finsupp.single (B + C) 1 - Finsupp.single B 1 -
    Finsupp.single C 1
  have hdeg : divisorDegree E D = 0 := by
    simp only [D, map_sub, map_add, divisorDegree_single]; norm_num
  have hsum : divisorSum E D = 0 := by
    simp only [D, map_sub, map_add, divisorSum_single, one_smul]; abel
  obtain ⟨t, ht, htD⟩ := exists_divisorOf_eq E hdeg hsum
  refine ⟨t, ht, fun T hT => ?_⟩
  rw [← divisorOf_apply, htD]
  have h1 : B + C ≠ T := fun h => hC2 (h ▸ hT)
  have h2 : B ≠ T := fun h => hB (h ▸ hT)
  have h3 : C ≠ T := fun h => hC1 (h ▸ hT)
  simp only [D, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, if_neg h1, if_neg h2,
    if_neg h3]
  by_cases h0 : T = 0
  · subst h0; simp
  · rw [if_neg (Ne.symm h0), if_neg h0]; simp
end GroundTheory.Arith.Abelian.Isogeny
