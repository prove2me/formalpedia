-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.invariant_norm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:03.450248+00:00
-- url     : https://prove2.me/submissions/d15698de-cf8e-4ca4-99bd-0b2a8f853e95

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : InvariantNorm := by
  intro A _ Δ _ _ _ φ γ π q r E u t w hφ hγ hφπ hw hwπ hr hq hE hγπ hu
  have hprod : ∀ (d : Δ) (f : Δ → A), d • ∏ x, f x = ∏ x, d • f x :=
    fun d f => map_prod (MulSemiringAction.toRingHom Δ A d) f univ
  have hinv : ∀ (a : A) (d : Δ), d • (∏ d' : Δ, d' • a) = ∏ d' : Δ, d' • a := by
    intro a d
    rw [hprod]
    simp only [smul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft d) _ _ (fun _ => rfl)
  have hgen : ∀ (s : Finset Δ) (c : Δ → A),
      ∃ t', ∏ d ∈ s, (u + π * c d) = u ^ s.card + π * t' := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨t', ht'⟩ := ih
      refine ⟨c a * (u ^ s.card + π * t') + u * t', ?_⟩
      rw [prod_insert ha, ht', card_insert_of_notMem ha]
      ring
  refine ⟨hinv π, ⟨∏ d, w d, ?_, ?_⟩, ⟨∏ d : Δ, d • r, ?_, hinv r, ?_⟩, ?_⟩
  · exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun d _ => hw d)
  · simp only [hwπ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      (fun d _ => hr.map (MulSemiringAction.toRingHom Δ A d))
  · rw [map_prod]
    simp only [hφ, hφπ, hq, smul_mul', hE]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
    ring
  · obtain ⟨t', ht'⟩ := hgen univ (fun d => w d * d • t)
    refine ⟨t', ?_⟩
    rw [map_prod, ← card_univ, ← ht', ← prod_mul_distrib]
    refine prod_congr rfl fun d _ => ?_
    rw [hγ, hγπ, smul_mul', smul_add, smul_mul', hu, hwπ]
    ring
end Formalism.RepresentationBoundsCohomology.N1
