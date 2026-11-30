-- Prove2me | solution 1 for Formalism.HermitianLattices.StabilizerLevels.PfB.hostQuadSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:25.126192+00:00
-- url     : https://prove2.me/submissions/dd1651d8-0a76-4acd-a6bf-0daa5c21457b

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Theorems.hex_95.hex_63.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_sqf3
import Theorems.hex_9d.hex_c3.Thm_P2M_Formalism_HermitianLattices_StabilizerLevels_PfB_sgn_one__2dd49ce952e8
import Theorems.hex_6c.hex_2a.Thm_P2M_Formalism_HermitianLattices_StabilizerLevels_PfB_sgn_neg__b69ced4290be
import Theorems.hex_db.hex_0a.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_act_zeta
import Theorems.hex_87.hex_54.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_cheb_mem
import Theorems.hex_b4.hex_4c.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_coreQ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ba.hex_ef.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
open Formalism.HermitianLattices.StabilizerLevels.PfB
open NumberField IntermediateField
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
namespace Formalism.HermitianLattices.StabilizerLevels.PfB
theorem _root_.solution : HostQuadSub := by
  intro e q d he hqd L _ _ ζ a b h m hm
  obtain ⟨hGal, -, hmul, hbij⟩ := layerGalois (e + 2) q d (by omega) hqd L ζ a b h
  have hζ0 : ζ ≠ 0 := h.1.ne_zero (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = ζ ^ (2 ^ (e - 1)) := ⟨_, rfl⟩
  have hr4 : r ^ 4 = -1 := by
    have hp : IsPrimitiveRoot (ζ ^ (2 ^ (e + 1))) 2 :=
      h.1.pow (by positivity) (by rw [← pow_succ])
    have : r ^ 4 = ζ ^ (2 ^ (e + 1)) := by
      rw [hr, ← pow_mul]
      congr 1
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [this]
    exact hp.eq_neg_one_of_two_right
  obtain ⟨s, hs⟩ : ∃ s, s = r - r ^ 3 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 2 := by
    rw [hs]; linear_combination (r ^ 2 - 2) * hr4
  have hsE : s ∈ hostE ζ a b := by
    have h1 := (cheb_mem hζ0 (2 ^ (e - 1))).1
    have : ζ⁻¹ ^ (2 ^ (e - 1)) = - r ^ 3 := by
      rw [inv_pow, ← hr]
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : L) * hr4
    rw [this, ← hr, ← sub_eq_add_neg, ← hs] at h1
    exact (le_sup_right : F1 ζ ≤ hostE ζ a b) h1
  have ha2 : a ^ 2 = -(q : L) := h.2.1
  have hb2 : b ^ 2 = -(d : L) := h.2.2.1
  constructor
  · rintro ⟨x, hx⟩
    have hXm : (x : L) ^ 2 = (m : L) := by
      have := congrArg (fun z : hostE ζ a b => (z : L)) hx
      simpa using this
    obtain ⟨τ₁, h1⟩ := hbij.2 ((1, -1, 1) : GalL (e + 2))
    obtain ⟨τ₂, h2⟩ := hbij.2 ((1, 1, -1) : GalL (e + 2))
    obtain ⟨τ₃, h3⟩ := hbij.2 ((u5 (e + 2), 1, 1) : GalL (e + 2))
    have sq : ∀ (τ : Gal(L/ℚ)) (z : L) (n : ℤ), z ^ 2 = (n : L) → (τ z) ^ 2 = z ^ 2 := by
      intro τ z n hz
      rw [← map_pow, hz, map_intCast]
    have sgnX : ∀ τ : Gal(L/ℚ), ∃ i : ℕ, i ≤ 1 ∧ τ (x : L) = (-1) ^ i * x := by
      intro τ
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq τ x m hXm) with h | h
      · exact ⟨0, by omega, by simp [h]⟩
      · exact ⟨1, le_refl _, by simp [h]⟩
    have ha2' : a ^ 2 = ((-(q : ℤ) : ℤ) : L) := by push_cast; exact ha2
    have hb2' : b ^ 2 = ((-(d : ℤ) : ℤ) : L) := by push_cast; exact hb2
    have t1ζ : τ₁ ζ = ζ := by simpa using act_zeta h τ₁ 1 (by rw [h1]; simp)
    have t2ζ : τ₂ ζ = ζ := by simpa using act_zeta h τ₂ 1 (by rw [h2]; simp)
    have t3ζ : τ₃ ζ = ζ ^ 5 := act_zeta h τ₃ 5 (by rw [h3]; simp [u5])
    have t1a : τ₁ a = -a := sgn_neg' (congrArg (fun g : GalL (e + 2) => g.2.1) h1) (sq _ _ _ ha2')
    have t1b : τ₁ b = b := sgn_one' (congrArg (fun g : GalL (e + 2) => g.2.2) h1)
    have t2a : τ₂ a = a := sgn_one' (congrArg (fun g : GalL (e + 2) => g.2.1) h2)
    have t2b : τ₂ b = -b := sgn_neg' (congrArg (fun g : GalL (e + 2) => g.2.2) h2) (sq _ _ _ hb2')
    have t3a : τ₃ a = a := sgn_one' (congrArg (fun g : GalL (e + 2) => g.2.1) h3)
    have t3b : τ₃ b = b := sgn_one' (congrArg (fun g : GalL (e + 2) => g.2.2) h3)
    have t1s : τ₁ s = s := by rw [hs, hr]; simp [t1ζ]
    have t2s : τ₂ s = s := by rw [hs, hr]; simp [t2ζ]
    have t3s : τ₃ s = -s := by
      have : τ₃ r = r ^ 5 := by rw [hr, map_pow, t3ζ, ← pow_mul, ← pow_mul, mul_comm]
      rw [hs, map_sub, map_pow, this]
      linear_combination (r - r ^ 11 + r ^ 7 - r ^ 3) * hr4
    obtain ⟨i1, hi1, e1⟩ := sgnX τ₁
    obtain ⟨i2, hi2, e2⟩ := sgnX τ₂
    obtain ⟨i3, hi3, e3⟩ := sgnX τ₃
    have key := coreQ hqd h τ₁ τ₂ τ₃ h1 h2 h3 (x : L) (s ^ i3 * a ^ i1 * b ^ i2) x.2
      (mul_mem (mul_mem (pow_mem hsE _) (pow_mem (a_mem ζ a b) _)) (pow_mem (b_mem ζ a b) _))
      m ((2 : ℤ) ^ i3 * (-(q : ℤ)) ^ i1 * (-(d : ℤ)) ^ i2) hm (sqf3 q d hqd i1 i2 i3 hi1 hi2 hi3) hXm
      (by
        push_cast
        rw [← ha2, ← hb2, ← hs2]; ring)
      (by rw [e1]; simp only [map_mul, map_pow, t1s, t1a, t1b]; rw [neg_pow a]; ring)
      (by rw [e2]; simp only [map_mul, map_pow, t2s, t2a, t2b]; rw [neg_pow b]; ring)
      (by rw [e3]; simp only [map_mul, map_pow, t3s, t3a, t3b]; rw [neg_pow s]; ring)
    rw [key]
    interval_cases i1 <;> interval_cases i2 <;> interval_cases i3 <;> simp <;> ring_nf <;> simp
  · have hA : (aE ζ a b) ^ 2 = -(q : hostE ζ a b) := Subtype.ext (by simpa [aE] using ha2)
    have hB : (bE ζ a b) ^ 2 = -(d : hostE ζ a b) := Subtype.ext (by simpa [bE] using hb2)
    let sE : hostE ζ a b := ⟨s, hsE⟩
    have hS : sE ^ 2 = 2 := by
      apply Subtype.ext
      show s ^ 2 = ((2 : hostE ζ a b) : L)
      rw [hs2]
      exact (map_ofNat (hostE ζ a b).val 2).symm
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sE, by rw [hS]; simp⟩
    · exact ⟨aE ζ a b, by rw [hA]; simp⟩
    · exact ⟨bE ζ a b, by rw [hB]; simp⟩
    · exact ⟨aE ζ a b * bE ζ a b, by rw [mul_pow, hA, hB]; push_cast; ring⟩
    · exact ⟨sE * aE ζ a b, by rw [mul_pow, hA, hS]; push_cast; ring⟩
    · exact ⟨sE * bE ζ a b, by rw [mul_pow, hB, hS]; push_cast; ring⟩
    · exact ⟨sE * aE ζ a b * bE ζ a b, by rw [mul_pow, mul_pow, hA, hB, hS]; push_cast; ring⟩
end Formalism.HermitianLattices.StabilizerLevels.PfB
