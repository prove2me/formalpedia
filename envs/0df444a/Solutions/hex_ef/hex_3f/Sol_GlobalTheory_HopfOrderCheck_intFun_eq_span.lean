-- Prove2me | solution 1 for GlobalTheory.HopfOrderCheck.intFun_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:43.687139+00:00
-- url     : https://prove2.me/submissions/c77b4db4-21db-4fcc-a354-4ec231eae19d

import Mathlib
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HopfOrderCheck
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.HopfOrderCheck
theorem _root_.solution {X : Type} [Fintype X] [DecidableEq X] :
    intFun (C := C) R X = Submodule.span R (Set.range fun j x => (1 : Matrix X X C) x j) := by
  apply le_antisymm
  · intro f hf
    choose r hr using hf
    refine (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨r, ?_⟩
    ext x
    simp [Finset.sum_apply, Algebra.smul_def, Matrix.one_apply, hr]
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨j, rfl⟩ x
    by_cases h : x = j
    · exact ⟨1, by simp [Matrix.one_apply, h]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
end GlobalTheory.HopfOrderCheck
