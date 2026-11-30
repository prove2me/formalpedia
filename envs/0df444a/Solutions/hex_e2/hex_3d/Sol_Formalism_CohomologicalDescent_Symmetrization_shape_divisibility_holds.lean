-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.shape_divisibility_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:49:06.693236+00:00
-- url     : https://prove2.me/submissions/325d3c95-8fed-48c0-87d3-b82d0db27b36

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_98.hex_fc.Thm_Formalism_CohomologicalDescent_Symmetrization_shape_bounds_of_mem_shapes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : ShapeDvd := by
  intro p w i q lam2 hw tau htau
  obtain ⟨hb, hsum⟩ := shape_bounds_of_mem_shapes htau
  refine ⟨?_, ?_, ?_⟩
  · unfold shapePoly
    exact monic_prod_of_monic _ _ fun a _ => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  · unfold shapePoly
    rw [natDegree_prod_of_monic _ _ fun a _ => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    have : ∀ a : Fin q, (∏ j ∈ Finset.Ico (lam2 a) (tau a), (X - C ((j : ℤ) - (a.val : ℤ)) : ℤ[X])).natDegree =
        tau a - lam2 a := by
      intro a
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
        Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
      simp
    rw [Finset.sum_congr rfl fun a _ => this a]
    have h2 : ∑ a, (tau a - lam2 a) + ∑ a, lam2 a = ∑ a, tau a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hb a).1
    omega
  · unfold shapePoly DnPoly
    rw [Finset.prod_sigma']
    set s : Finset (Σ _ : Fin q, ℕ) := Finset.univ.sigma fun a => Finset.Ico (lam2 a) (tau a) with hs
    have hmaps : ∀ x ∈ s, x.2 + q - x.1.val ∈ Finset.range (q + w + i) := by
      intro x hx
      rw [hs, Finset.mem_sigma, Finset.mem_Ico] at hx
      have h1 := (hb x.1).2
      have h2 := hw x.1
      have h3 := x.1.isLt
      rw [Finset.mem_range]
      omega
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ => ?_
    have hfib : ∏ x ∈ s with x.2 + q - x.1.val = k, (X - C ((x.2 : ℤ) - (x.1.val : ℤ)) : ℤ[X]) =
        (X - C ((k : ℤ) - (q : ℤ))) ^ (s.filter fun x => x.2 + q - x.1.val = k).card := by
      rw [Finset.prod_congr rfl (g := fun _ => (X - C ((k : ℤ) - (q : ℤ)) : ℤ[X])), Finset.prod_const]
      intro x hx
      rw [Finset.mem_filter] at hx
      have h3 := x.1.isLt
      have : (x.2 : ℤ) - (x.1.val : ℤ) = (k : ℤ) - (q : ℤ) := by omega
      rw [this]
    rw [hfib]
    apply pow_dvd_pow
    calc (s.filter fun x => x.2 + q - x.1.val = k).card
        ≤ LD.boxesOfContent lam2 tau ((k : ℤ) - (q : ℤ)) := by
          unfold LD.boxesOfContent
          refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter, hs, Finset.mem_sigma, Finset.mem_Ico] at hx
            have h3 := x.1.isLt
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
          · intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            have h3 := x.1.isLt
            have h4 := y.1.isLt
            obtain ⟨x1, x2⟩ := x
            obtain ⟨y1, y2⟩ := y
            simp only at hxy hx hy h3 h4
            subst hxy
            have : x2 = y2 := by omega
            rw [this]
      _ ≤ LD.mu p w i lam2 ((k : ℤ) - (q : ℤ)) := by
          unfold LD.mu
          exact Finset.le_sup (f := fun tau => LD.boxesOfContent lam2 tau ((k : ℤ) - (q : ℤ))) htau
end Formalism.CohomologicalDescent.Symmetrization
