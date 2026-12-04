-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.sum_reps_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:20.069115+00:00
-- url     : https://prove2.me/submissions/386aa637-5292-4741-9055-c41b4c1e6780

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution {M P : AddSubgroup V} {S : Finset V} (hS : IsReps M P S) (ℓ : V → V)
    (hP : ∀ x ∈ P, ℓ x ∈ P) (hinj : ∀ x ∈ P, ∀ y ∈ P, ℓ x - ℓ y ∈ M → x - y ∈ M)
    (f : V → ℂ) (hf : ∀ x ∈ P, ∀ y ∈ M, f (x + y) = f x) :
    ∑ x ∈ S, f (ℓ x) = ∑ x ∈ S, f x := by
  obtain ⟨h1, h2, h3⟩ := hS
  have hex : ∀ x ∈ S, ∃ s ∈ S, ℓ x - s ∈ M := fun x hx => h3 _ (hP x (h1 x hx))
  choose! r hr1 hr2 using hex
  have hfr : ∀ x ∈ S, f (ℓ x) = f (r x) := by
    intro x hx
    have := hf (r x) (h1 _ (hr1 x hx)) (ℓ x - r x) (hr2 x hx)
    rwa [add_sub_cancel] at this
  have hinjr : Set.InjOn r S := by
    intro x hx y hy hxy
    refine h2 x hx y hy (hinj x (h1 x hx) y (h1 y hy) ?_)
    have : ℓ x - ℓ y = (ℓ x - r x) - (ℓ y - r y) := by rw [hxy]; abel
    rw [this]; exact M.sub_mem (hr2 x hx) (hr2 y hy)
  have himg : S.image r = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hr1) (by rw [Finset.card_image_of_injOn hinjr])
  calc ∑ x ∈ S, f (ℓ x) = ∑ x ∈ S, f (r x) := Finset.sum_congr rfl hfr
    _ = ∑ y ∈ S.image r, f y := (Finset.sum_image hinjr).symm
    _ = ∑ x ∈ S, f x := by rw [himg]
end Formalism.L2.PairingIndexBounds.Eq.J
