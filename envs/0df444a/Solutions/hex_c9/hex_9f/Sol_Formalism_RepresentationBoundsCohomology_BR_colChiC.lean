-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.colChiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:15.301966+00:00
-- url     : https://prove2.me/submissions/773ac318-cb97-46b5-918b-9d1651b43ac4

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Theorems.hex_65.hex_55.Thm_Formalism_RepresentationBoundsCohomology_BR_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatColChiC := by
  intro O _ A T' G _ _ _ _ M _ _ _ _ r χ E e₁ δ ι _ D j Kc k0 he hE hk φ l
  obtain ⟨_, hsig, _, hy⟩ := rel A T' G M r χ E e₁ δ ι D j Kc k0 φ l
  have hs : ∀ a, φ (sigGen r χ E e₁ δ D j Kc k0 l a) = 0 := fun a => by rw [← hsig a, he]
  show Submodule.Quotient.mk (restrictCocycles1 (uRep O (M := M) r χ) (D l)
      (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ)) =
    (0 : H1z (resRep (uRep O (M := M) r χ) (D l)))
  rw [Submodule.Quotient.mk_eq_zero]
  show ((restrictCocycles1 (uRep O (M := M) r χ) (D l) (colPsi (O := O) (M := M) r χ E e₁ δ D j Kc k0 φ) :
      coZ1s (resRep (uRep O (M := M) r χ) (D l))) : D l → M) ∈
    LinearMap.range (coD0 (resRep (uRep O (M := M) r χ) (D l)))
  rw [LinearMap.mem_range]
  refine ⟨-φ (nuGen r χ E e₁ δ D j Kc k0 l), ?_⟩
  funext g
  show uElt r χ (g : G) • -φ (nuGen r χ E e₁ δ D j Kc k0 l) - -φ (nuGen r χ E e₁ δ D j Kc k0 l) =
    φ (yGen r χ E e₁ δ D j Kc k0 (g : G))
  obtain ⟨a0, ha0⟩ := hk l g
  have h := hy g g.2
  simp only [hs, smul_zero, Finset.sum_const_zero, zero_add, ha0, mul_smul, hE] at h
  rw [eq_neg_of_add_eq_zero_left h, smul_neg]
  abel
end Formalism.RepresentationBoundsCohomology.BR
