-- Prove2me | solution 1 for GlobalTheory.XiQuotient.isAdicComplete_of_equiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:40.477793+00:00
-- url     : https://prove2.me/submissions/7f8d6f11-76df-4d99-b629-7cf39849f524

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Theorems.hex_ed.hex_a3.Thm_GlobalTheory_XiQuotient_isAdicComplete_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {R : Type} [CommRing R] (π : R)
namespace GlobalTheory.XiQuotient
theorem _root_.solution {ι Q M : Type} [AddCommGroup Q] [Module R Q] [AddCommGroup M]
    [Module R M] (hQ : IsAdicComplete (Ideal.span {π}) Q) (e : M ≃ₗ[R] (ι → Q)) :
    IsAdicComplete (Ideal.span {π}) M := by
  obtain ⟨h1, h2⟩ := (isAdicComplete_iff π).1 hQ
  refine (isAdicComplete_iff π).2 ⟨fun x hx => ?_, fun u hu => ?_⟩
  · apply e.injective
    rw [map_zero]
    funext i
    refine h1 _ fun n => ?_
    obtain ⟨z, hz⟩ := hx n
    exact ⟨e z i, by rw [← hz, map_smul]; rfl⟩
  · have : ∀ i, ∃ L : Q, ∀ n : ℕ, ∃ z : Q, π ^ n • z = e (u n) i - L := by
      intro i
      refine h2 (fun n => e (u n) i) fun n => ?_
      obtain ⟨z, hz⟩ := hu n
      refine ⟨e z i, ?_⟩
      have := congrFun (congrArg e hz) i
      rw [map_smul, map_sub] at this
      exact this
    choose L z hz using this
    refine ⟨e.symm L, fun n => ⟨e.symm (fun i => z i n), ?_⟩⟩
    apply e.injective
    rw [map_smul, map_sub, e.apply_symm_apply, e.apply_symm_apply]
    funext i
    exact hz i n
end GlobalTheory.XiQuotient
