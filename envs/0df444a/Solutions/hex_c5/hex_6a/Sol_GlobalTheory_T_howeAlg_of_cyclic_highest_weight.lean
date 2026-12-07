-- Prove2me | solution 1 for GlobalTheory.T.howeAlg_of_cyclic_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:32:16.127147+00:00
-- url     : https://prove2.me/submissions/e5b00731-438e-4ac5-b03f-653d16c1ee82

import Mathlib
import Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclic
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclicStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f7.hex_87.Thm_GlobalTheory_HoweR_howe_finiteLength_uniqueMaximal_of_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) [Fintype T] [DecidableEq T] (R S : T → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (a : ∀ w, Mat (R w) (S w) →ₗ[ℂ] Module.End ℂ V), (∀ w, Good (a w)) → (∀ w w', w ≠ w' → ∀ Z Z' v, a w Z (a w' Z' v) = a w' Z' (a w Z v)) → ∀ (C : Submodule ℂ V) (α β α' β' : T → ℂ), (∀ w, QuadMod (a w) (α w) (β w) (α' w) (β' w) C ⊤) → (∀ B : ℚ, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ ∀ μ : ∀ w, Ix (R w) (S w) → ℚ, (∀ w c, |μ w c| ≤ B) → (⨅ w, hwSub (a w) (μ w)) ≤ U ⊔ C) → (∃ (μ : ∀ w, Ix (R w) (S w) → ℚ) (v : V), (∀ w, v ∈ hwSub (a w) (μ w)) ∧ (∀ N : Submodule ℂ V, (∀ w, Stab (a w) N) → C ≤ N → v ∈ N → N = ⊤) ∧ (⨅ w, hwSub (a w) (μ w)) ≤ Submodule.span ℂ {v} ⊔ C) → HoweAlg a C := by
  first | exact @GlobalTheory.HoweR.howe_finiteLength_uniqueMaximal_of_cyclic | exact GlobalTheory.HoweR.howe_finiteLength_uniqueMaximal_of_cyclic | (intros; apply GlobalTheory.HoweR.howe_finiteLength_uniqueMaximal_of_cyclic <;> assumption)
end _root_.GlobalTheory.T
