-- Prove2me | Theorems.hex_38.hex_50.Thm_ReciprocityTheory_GeometryOfNumbersTheory_covolume_latE
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.covolume_latE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:32.586014+00:00
-- url     : https://prove2.me/theorems/3850601a-1a39-52ba-94e5-b8c8aa9d60af
-- title:
--   Geometry Of Numbers Theory: covolume lat E
-- statement:
--   The Geometry Of Numbers Theory construction uses the covolume lat E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStB.lean#L218-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStB.lean#L218-L229

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.covolume_latE {E : Submodule (𝓞 K) V} (hE : E.FG) {r : ℕ} {v : Fin r → V}
    (hv : IsFrame K E v) :
    haveI := discrete_latE hE hv; haveI := isZLattice_latE hE hv
    ZLattice.covolume (latE hv.2.1 E) = ZLattice.covolume (lat0 K r) /
      ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup : ℝ) := by sorry
