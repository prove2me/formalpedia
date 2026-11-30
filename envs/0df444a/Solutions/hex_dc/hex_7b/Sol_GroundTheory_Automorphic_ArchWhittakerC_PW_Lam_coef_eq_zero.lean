-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.Lam_coef_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:01.835342+00:00
-- url     : https://prove2.me/submissions/407de84d-3507-4c2a-a770-9b9b750186d1

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_e0.hex_62.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_const_mul
import Theorems.hex_71.hex_4f.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_sum
import Theorems.hex_e0.hex_41.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_congr
import Theorems.hex_c9.hex_09.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_coeff_eq_zero_of_forall
import Theorems.hex_a7.hex_30.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_coef_expand
import Theorems.hex_54.hex_af.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_continuous_coef
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (hg : Continuous g)
    (h0 : ∀ (n : ℕ) (q : ℤ) (s r : ℂ), abelian₂ g q (fun k =>
      (ent 0 0 k + r * ent 0 1 k + s * ent 1 0 k + s * r * ent 1 1 k) ^ n) = 0) :
    ∀ (N m d : ℕ) (q : ℤ), m ≤ N → d ≤ N → abelian₂ g q (coef N m d) = 0 := by
  intro N m d q hm hd

  have h1 : ∀ r : ℂ, abelian₂ g q (fun k => (ent 1 0 k + r * ent 1 1 k) ^ m *
      (ent 0 0 k + r * ent 0 1 k) ^ (N - m)) = 0 := by
    intro r
    have hB : Continuous fun k => ent 1 0 k + r * ent 1 1 k :=
      (continuous_ent 1 0).add (continuous_const.mul (continuous_ent 1 1))
    have hA : Continuous fun k => ent 0 0 k + r * ent 0 1 k :=
      (continuous_ent 0 0).add (continuous_const.mul (continuous_ent 0 1))
    have hc : ∀ s : ℂ, ∑ j ∈ range (N + 1), s ^ j * ((N.choose j : ℂ) *
        abelian₂ g q (fun k => (ent 1 0 k + r * ent 1 1 k) ^ j * (ent 0 0 k + r * ent 0 1 k) ^ (N - j)))
          = 0 := by
      intro s
      have e : ∀ k, (ent 0 0 k + r * ent 0 1 k + s * ent 1 0 k + s * r * ent 1 1 k) ^ N =
          ∑ j ∈ range (N + 1), s ^ j * ((N.choose j : ℂ) *
            ((ent 1 0 k + r * ent 1 1 k) ^ j * (ent 0 0 k + r * ent 0 1 k) ^ (N - j))) := by
        intro k
        rw [show ent 0 0 k + r * ent 0 1 k + s * ent 1 0 k + s * r * ent 1 1 k =
          s * (ent 1 0 k + r * ent 1 1 k) + (ent 0 0 k + r * ent 0 1 k) by ring, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]; ring
      have := h0 N q s r
      rw [Lam_congr q e, Lam_sum hg q _ (f := fun (j : ℕ) k => s ^ j * ((N.choose j : ℂ) *
            ((ent 1 0 k + r * ent 1 1 k) ^ j * (ent 0 0 k + r * ent 0 1 k) ^ (N - j))))
        (fun j => continuous_const.mul (continuous_const.mul ((hB.pow j).mul (hA.pow _))))] at this
      simp_rw [Lam_const_mul] at this
      exact this
    have h := coeff_eq_zero_of_forall hc m hm
    have hne : (N.choose m : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    exact (mul_eq_zero.1 h).resolve_left hne

  refine coeff_eq_zero_of_forall (N := N) (a := fun j => abelian₂ g q (coef N m j)) (fun r => ?_) d hd
  have := h1 r
  rw [Lam_congr q (coef_expand N m hm r), Lam_sum hg q _ (f := fun (j : ℕ) k => r ^ j * coef N m j k)
    (fun j => continuous_const.mul (continuous_coef N m j))] at this
  simp_rw [Lam_const_mul] at this
  exact this
end GroundTheory.Automorphic.ArchWhittakerC.PW
