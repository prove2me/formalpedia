-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.res_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:59.070651+00:00
-- url     : https://prove2.me/submissions/cdea7e29-964e-45a0-8a3b-90adc5ee8011

import Definitions.hex_1c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgVring
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AddMulSelfEqOfOrthogonalIdempotents
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Definitions.hex_d3.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PointField
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_32.hex_47.Thm_UpperTheory_V_Fr_PF_residues
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_77.hex_76.Thm_UpperTheory_V_Fr_idem
import Theorems.hex_d1.hex_0e.Thm_UpperTheory_V_Fr_star
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr.PF
private theorem w_facts {n : ℕ} (hn : n = 2 ∨ n = 3) :
    (∀ i, w n i = 1 ∨ w n i = 0 ∨ w n i = -1) ∧ (∀ i j, w n i = w n j → i = j) ∧ (∀ i, w n i.rev = - w n i) ∧
    ∀ i j k m, 0 < w n i - w n j → w n k - w n m < 0 → j = k ∨ m = i ∨ i.rev = k ∨ m = j.rev := by
  rcases hn with rfl | rfl <;> simp only [w] <;> decide
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}
end UpperTheory.V.Fr.PF
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}
namespace UpperTheory.V.Fr.PF
theorem _root_.solution (hF : F.Ok C₀) (hn : n = 2 ∨ n = 3) (C : Type) [CommRing C] [Algebra O C] [IsCO O C]
    (K : Type) [CommRing K] [Algebra C K] (hinj : Function.Injective (algebraMap C K)) (ρ : NRep F n K)
    (hI : Integral O C ρ) :
    (∀ g i, ∃ c : C, algebraMap C K c = ρ.r g i i ∧
      res O C c = ((F.Ψ g ^ w n i : (ResidueField O)ˣ) : ResidueField O)) ∧
    ∀ i j, i ≠ j → ∀ x ∈ Submodule.span C (Set.range fun g => ρ.r g i j),
      ∀ y ∈ Submodule.span C (Set.range fun g => ρ.r g j i), ∃ c ∈ maximalIdeal C, algebraMap C K c = x * y := by
  letI : Algebra C (ResidueField O) := (res O C).toRingHom.toAlgebra
  have halg : ∀ c, algebraMap C (ResidueField O) c = res O C c := fun _ => rfl
  obtain ⟨t, ⟨_, ht⟩, htr⟩ := hI.tr
  obtain ⟨ζ, hζ, hzd⟩ := hI.ze
  have hwf := w_facts hn
  let χ : Fin n → F.G0 →* ResidueField O := fun j =>
    (Units.coeHom _).comp ((zpowGroupHom (w n j)).comp (F.Ψ.comp F.del.ker.subtype))
  have hχ : ∀ j g, χ j g = ((F.Ψ g ^ w n j : (ResidueField O)ˣ) : ResidueField O) := fun _ _ => rfl
  set u := F.Ψ ↑F.g0 with hu
  have hstar : F.Ψ ↑(F.star F.g0) = u⁻¹ := (star hF).2.2.1 F.g0
  have hd : (u : ResidueField O) - ((u⁻¹ : (ResidueField O)ˣ) : ResidueField O) ≠ 0 := by
    intro h
    apply hF.baseSubgroup_spec
    rw [← hu]
    have h' : u = u⁻¹ := Units.ext (sub_eq_zero.1 h)
    rw [pow_two]
    nth_rewrite 2 [h']
    exact mul_inv_cancel u
  have key := residues (k := ResidueField O) (r := ρ.r) hinj (idem hF hn C K ρ hI) χ
    (fun g => ⟨t g, htr g, by rw [halg, ht g]; simp only [hχ]⟩)
    F.g0 (F.star F.g0) (fun i => (w n i : C) * ζ)
    (by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, hzd i, map_mul, map_intCast]
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact ρ.diag i j hij)
    (by
      intro j
      rw [hχ, hχ, hstar, halg, map_mul, map_intCast, hζ, ← hu]
      rcases hwf.1 j with h | h | h <;> rw [h] <;> simp <;> ring)
    (by
      intro i j h
      simp only [halg, map_mul, map_intCast, hζ, ← hu] at h
      have h' := mul_right_cancel₀ hd h
      have hz : ((w n i - w n j : ℤ) : ResidueField O) = 0 := by
        push_cast
        rw [h', sub_self]
      have hdvd := (CharP.intCast_eq_zero_iff (ResidueField O) l _).1 hz
      have hl2 := hF.l_odd
      have hl : (3 : ℤ) ≤ l := by
        have := (Fact.out : l.Prime).two_le
        omega
      have h0 : w n i - w n j = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]
        rcases hwf.1 i with a | a | a <;> rcases hwf.1 j with b | b | b <;> constructor <;> omega
      exact hwf.2.1 i j (by omega))
  refine ⟨fun g i => ?_, fun i j hij x hx y hy => ?_⟩
  · obtain ⟨c, h1, h2⟩ := key.1 g i
    exact ⟨c, h1, by rw [← halg, h2, hχ]⟩
  · obtain ⟨c, h1, h2⟩ := key.2 i j hij x hx y hy
    exact ⟨c, (res_eq_zero_iff O C c).1 (by rw [← halg]; exact h2), h1⟩
end UpperTheory.V.Fr.PF
