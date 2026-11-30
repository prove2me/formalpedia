-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.stepHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:36.833092+00:00
-- url     : https://prove2.me/submissions/d9173717-bf04-471a-a52f-a5738b97eeba

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Theorems.hex_23.hex_d0.Thm_LateralTheory_E_AICExtPf_finite_roots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
namespace LateralTheory.E.AICExtPf
theorem _root_.solution : Function.Injective (stepHom R) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hmem : MvPolynomial.C r ∈ stepIdeal R := Ideal.Quotient.eq_zero_iff_mem.1 hr
  obtain ⟨S, hS, hx⟩ := Submodule.mem_span_finite_of_mem_span hmem
  rw [← Set.image_univ] at hS
  obtain ⟨F, -, rfl⟩ := Finset.subset_set_image_iff.1 hS
  obtain ⟨T, _, φ, hφ, hF⟩ := finite_roots R F
  let v : MonP R → T := fun p => if h : p ∈ F then (hF p h).choose else 0
  let ev := MvPolynomial.eval₂Hom φ v
  have hk : Ideal.span (↑(F.image fun p : MonP R => p.1.eval₂ MvPolynomial.C (MvPolynomial.X p)) :
      Set (MvPolynomial (MonP R) R)) ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    rw [SetLike.mem_coe, RingHom.mem_ker, hom_eval₂, MvPolynomial.eval₂Hom_comp_C]
    have : ev (MvPolynomial.X p) = (hF p hp).choose := by
      simp [ev, v, hp]
    rw [this, ← eval_map]
    exact (hF p hp).choose_spec
  have h0 : ev (MvPolynomial.C r) = 0 := RingHom.mem_ker.1 (hk hx)
  have : ev (MvPolynomial.C r) = φ r := by simp [ev]
  exact (injective_iff_map_eq_zero φ).1 hφ r (this ▸ h0)
end LateralTheory.E.AICExtPf
