-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FundGen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:24.190069+00:00
-- url     : https://prove2.me/submissions/ea6b4b69-1c09-4e3b-a704-6120bbd2c847

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Theorems.hex_bb.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_ringHom_eq_frob_pow
import Theorems.hex_2b.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_apply
import Theorems.hex_13.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_toHom_injective
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_mulChar_eq_of_gen
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_frob_pow_additive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen
namespace GlobalTheory.CompanionTheory.Ar.GR.FundGen
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ σ : MulChar F R, (∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) → orderOf σ = p ^ f - 1 ∧ (∀ χ : MulChar F R, ∃ m, 1 ≤ m ∧ m ≤ p ^ f - 1 ∧ χ = σ ^ m) ∧ (∀ n, (∀ a b, (σ ^ p ^ n) (a + b) - (σ ^ p ^ n) a - (σ ^ p ^ n) b ∈ Ideal.span {(p : R)})) ∧ (∀ τ : MulChar F R, (∀ a b, τ (a + b) - τ a - τ b ∈ Ideal.span {(p : R)}) → ∃ n < f, τ = σ ^ p ^ n) ∧ (∀ a b : F, a ≠ b → v (algebraMap R C (σ a - σ b)) = 1) := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc σ hσ
  have : IsDomain R := Function.Injective.isDomain (algebraMap R C) hv.hom_inj
  have hinj : Function.Injective σ := fun a b hab =>
    toHom_injective v R hv hp F σ hσ (by rw [toHom_apply, toHom_apply, hab])
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg' : ∀ y : Fˣ, y ∈ Submonoid.powers g := fun y => mem_powers_iff_mem_zpowers.2 (hg y)
  have hq : Fintype.card Fˣ = p ^ f - 1 := by rw [Fintype.card_units, hc]
  have hq1 : 1 ≤ p ^ f - 1 := hq ▸ Fintype.card_pos
  have hog : orderOf g = p ^ f - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hq]
  have hpowg : ∀ k : ℕ, (σ ^ k) (g : F) = σ (g : F) ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, pow_zero, MulChar.one_apply g.isUnit]
    · exact MulChar.pow_apply' σ hk.ne' _
  have hζ : IsPrimitiveRoot (σ (g : F)) (p ^ f - 1) := by
    refine ⟨?_, fun l hl => ?_⟩
    · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hog, pow_orderOf_eq_one, Units.val_one, map_one]
    · rw [← hog]
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      apply hinj
      rw [Units.val_pow_eq_pow_val, map_pow, hl, Units.val_one, map_one]
  have partB : ∀ χ : MulChar F R, ∃ m, 1 ≤ m ∧ m ≤ p ^ f - 1 ∧ χ = σ ^ m := by
    intro χ
    have hχ : χ (g : F) ^ (p ^ f - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hq, pow_card_eq_one, Units.val_one, map_one]
    have : NeZero (p ^ f - 1) := ⟨by omega⟩
    obtain ⟨i, hi, hi'⟩ := hζ.eq_pow_of_pow_eq_one hχ
    by_cases hi0 : i = 0
    · refine ⟨p ^ f - 1, hq1, le_rfl, mulChar_eq_of_gen g hg' _ _ ?_⟩
      rw [hpowg, hζ.pow_eq_one, ← hi', hi0, pow_zero]
    · refine ⟨i, Nat.one_le_iff_ne_zero.2 hi0, hi.le, mulChar_eq_of_gen g hg' _ _ ?_⟩
      rw [hpowg, hi']
  refine ⟨?_, partB, fun n => frob_pow_additive p F σ hσ n, ?_, ?_⟩
  · rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 h => ?_⟩
    · apply MulChar.ext
      intro a
      rw [MulChar.pow_apply' σ (by omega), ← map_pow, ← Units.val_pow_eq_pow_val, ← hq,
        pow_card_eq_one, Units.val_one, map_one, MulChar.one_apply (Units.isUnit a)]
    · have h3 := DFunLike.congr_fun h (g : F)
      rw [hpowg, MulChar.one_apply g.isUnit] at h3
      exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hm h3
  · intro τ hτ
    obtain ⟨m, hm1, hmq, rfl⟩ := partB τ
    have e : ∀ x : F, (σ ^ m) x = σ (x ^ m) := fun x => by
      rw [MulChar.pow_apply' σ (by omega), map_pow]
    have hadd : ∀ a b : F, (a + b) ^ m = a ^ m + b ^ m := by
      intro a b
      apply toHom_injective v R hv hp F σ hσ
      have h3 := map_add (toHom v R hv hp F (σ ^ m) hτ) a b
      rw [toHom_apply, toHom_apply, toHom_apply, e, e, e] at h3
      rw [map_add, toHom_apply, toHom_apply, toHom_apply, h3]
    let α : F →+* F :=
      { toFun := fun x => x ^ m
        map_one' := one_pow m
        map_mul' := fun a b => mul_pow a b m
        map_zero' := zero_pow (by omega)
        map_add' := hadd }
    obtain ⟨n, hn, hα⟩ := ringHom_eq_frob_pow p F f hc α
    refine ⟨n, hn, ?_⟩
    apply MulChar.ext
    intro a
    rw [e, MulChar.pow_apply' σ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ← map_pow]
    congr 1
    exact hα a
  · intro a b hab
    have h1 : σ a - σ b ∉ mIdeal v R hv := by
      intro hmem
      apply hab
      apply toHom_injective v R hv hp F σ hσ
      rw [toHom_apply, toHom_apply]
      exact Ideal.Quotient.eq.2 hmem
    rw [mem_mIdeal, not_lt] at h1
    exact le_antisymm (hv.map_le_one _) h1
end GlobalTheory.CompanionTheory.Ar.GR.FundGen
