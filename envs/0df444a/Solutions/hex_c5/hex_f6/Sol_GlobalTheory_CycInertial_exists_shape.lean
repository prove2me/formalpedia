-- Prove2me | solution 1 for GlobalTheory.CycInertial.exists_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:19:14.772109+00:00
-- url     : https://prove2.me/submissions/560c93a4-e766-4c34-83a9-d60b812a60bb

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_1d.hex_8a.Thm_GlobalTheory_CycInertial_val_le_one
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_CycInertial_val_sub_one_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1))) (r s : Algebra.adjoin ℤ ({z} : Set K))
    (hs : s ≠ 0) :
    (∃ r' u : Algebra.adjoin ℤ ({z} : Set K), ¬ gen z - 1 ∣ u ∧ (r : K) / s = r' / u) ∨
    (∃ u s' : Algebra.adjoin ℤ ({z} : Set K), ¬ gen z - 1 ∣ u ∧ s' ≠ 0 ∧
      (r : K) / s = u / ((z - 1) * s')) := by
  have hl := (Fact.out : l.Prime)
  have hn : l ^ (k + 1) ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : IsNoetherianRing (Algebra.adjoin ℤ ({z} : Set K)) :=
    isNoetherianRing_of_fg ⟨{z}, by simp⟩
  have hz1 : w (z - 1) < 1 := val_sub_one_lt w hl hw hz.pow_eq_one
  have hz0 : z - 1 ≠ 0 := fun h =>
    hz.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero k) hl.one_lt) (sub_eq_zero.mp h)
  have hnz : gen z - 1 ≠ 0 := fun h => hz0 (by simpa using congrArg Subtype.val h)
  have hnu : ¬ IsUnit (gen z - 1) := by
    intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have e := congrArg (fun t : Algebra.adjoin ℤ ({z} : Set K) => w (t : K)) hy
    push_cast [coe_gen] at e
    rw [map_mul, map_one] at e
    have h₁ : w (z - 1) * w (y : K) < 1 :=
      (mul_le_mul' (le_refl (w (z - 1))) (val_le_one w hn hz.pow_eq_one y)).trans_lt
        (by rwa [mul_one])
    exact absurd e h₁.ne
  obtain ⟨b, s₀, hs₀, hseq⟩ := WfDvdMonoid.max_power_factor' hs hnu
  have hs₀' : s₀ ≠ 0 := by rintro rfl; exact hs₀ (dvd_zero _)
  have hs₀K : (s₀ : K) ≠ 0 := by exact_mod_cast hs₀'
  by_cases hr : r = 0
  · left
    refine ⟨0, 1, fun h => hnu (isUnit_iff_dvd_one.mpr h), ?_⟩
    subst hr
    simp
  obtain ⟨a, r₀, hr₀, hreq⟩ := WfDvdMonoid.max_power_factor' hr hnu
  rcases le_or_gt b a with hab | hab
  · left
    obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    refine ⟨(gen z - 1) ^ c * r₀, s₀, hs₀, ?_⟩
    rw [hreq, hseq]
    push_cast [coe_gen]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hz0) hs₀K) hs₀K]
    ring
  · right
    obtain ⟨c, rfl⟩ : ∃ c, b = a + c + 1 := ⟨b - a - 1, by omega⟩
    refine ⟨r₀, (gen z - 1) ^ c * s₀, hr₀, mul_ne_zero (pow_ne_zero _ hnz) hs₀', ?_⟩
    rw [hreq, hseq]
    push_cast [coe_gen]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hz0) hs₀K)
      (mul_ne_zero hz0 (mul_ne_zero (pow_ne_zero _ hz0) hs₀K))]
    ring
end GlobalTheory.CycInertial
