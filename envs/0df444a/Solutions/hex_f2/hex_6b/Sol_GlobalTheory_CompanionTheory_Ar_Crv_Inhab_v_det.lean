-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.v_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:47.047818+00:00
-- url     : https://prove2.me/submissions/320eb373-33ca-4d9d-a28a-9aa7ec724582

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution {i : C.I} {n : ℕ}
    {b b' : Module.Basis (Fin n) K V} {L : AddSubgroup V} (h : IsLatOf C i b L)
    (h' : IsLatOf C i b' L) : C.v i (b.det b') = 1 := by
  have key : ∀ {b b' : Module.Basis (Fin n) K V}, IsLatOf C i b L → IsLatOf C i b' L →
      C.v i (b.det b') ≤ 1 := by
    intro b b' h h'
    rw [Module.Basis.det_apply, Matrix.det_apply']
    refine (C.v i).map_sum_le fun σ _ => ?_
    rw [map_mul, map_prod]
    refine mul_le_one' ?_ (Finset.prod_le_one' fun q _ => (h _).1 ((h' _).2 fun r => ?_) _)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    · by_cases e : q = r <;> simp [e, Finsupp.single_apply]
  have h1 : C.v i (b.det b') * C.v i (b'.det b) = 1 := by
    rw [← map_mul, Module.Basis.det_mul_det, Module.Basis.det_self, map_one]
  exact le_antisymm (key h h') (h1 ▸ mul_le_of_le_one_right' (key h' h))
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
