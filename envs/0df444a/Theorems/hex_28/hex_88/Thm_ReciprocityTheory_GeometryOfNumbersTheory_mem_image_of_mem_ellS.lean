-- Prove2me | Theorems.hex_28.hex_88.Thm_ReciprocityTheory_GeometryOfNumbersTheory_mem_image_of_mem_ellS
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.mem_image_of_mem_ellS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:33.440499+00:00
-- url     : https://prove2.me/theorems/28882bde-9a84-51db-9c1f-0b339d5e63e5
-- title:
--   Geometry Of Numbers Theory: mem image of mem ell S
-- statement:
--   The Geometry Of Numbers Theory construction uses the mem image of mem ell S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountSt.lean#L33-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountSt.lean#L33-L97

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountZSt
import Definitions.hex_5b.hex_12.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_EllipsoidSt
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module
open scoped ComplexOrder
open MeasureTheory
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open scoped Classical

theorem ReciprocityTheory.GeometryOfNumbersTheory.mem_image_of_mem_ellS (h : HermFam K V) (hinv : h.IsConjInv) {E : Submodule (𝓞 K) V}
    {r : ℕ} {v : Fin r → V} (hv : IsFrame K E v) {R : ℝ} (hR : 0 ≤ R) {y}
    (hy : y ∈ ellS h v R ∩ (latE hv.2.1 E : Set _)) :
    y ∈ crdEmb hv.2.1 '' smallVec h E R := by sorry
