-- Prove2me | solution 1 for CityQMoney.wiesner_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:14.70977+00:00
-- url     : https://prove2.me/submissions/97b3a00e-f2f3-491f-91d9-72d3cfccbebc

import Mathlib
import Definitions.hex_1b.hex_02.Def_CityQMoney

open scoped BigOperators Matrix ComplexOrder

namespace CityQMoney
open CityPRS

lemma wa_sum_fin1 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm (fun b => f (fun _ => b)) f
    (fun b => by congr 1)]
  simp [add_comm]

/-- Entries of `√12 · A_z`. -/
def waCoef (z o₁ o₂ a : Bool) : ℂ :=
  if xor (xor (xor z o₁) (xor z o₂)) (xor z a) then 0
  else if xor z o₁ || xor z o₂ || xor z a then 1 else 3

/-- The Stinespring matrix. -/
noncomputable def waV : Matrix (((Fin 1 → Bool) × (Fin 1 → Bool)) × (Bool × Fin 3))
    (Fin 1 → Bool) ℂ :=
  fun q a => waCoef q.2.1 (q.1.1 0) (q.1.2 0) (a 0) / 6

/-- The Molina–Vidick–Watrous cloner; each Kraus operator is split into three equal parts so
that all entries are rational. -/
noncomputable def waChan : Channel (Fin 1 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)) where
  Z := Bool × Fin 3
  V := waV

lemma wa_valid : waChan.IsValid := by
  intro a a'
  obtain ⟨b, rfl⟩ : ∃ b, a = fun _ => b := ⟨a 0, by funext i; rw [Subsingleton.elim i 0]⟩
  obtain ⟨b', rfl⟩ : ∃ b, a' = fun _ => b := ⟨a' 0, by funext i; rw [Subsingleton.elim i 0]⟩
  delta waChan
  dsimp only
  simp only [waV, Fintype.sum_prod_type, wa_sum_fin1, Fintype.sum_bool, Fin.sum_univ_three]
  cases b <;> cases b' <;> simp [waCoef, funext_iff] <;> norm_num

lemma wa_succ (ψ : (Fin 1 → Bool) → ℂ) (τ : (Fin 1 → Bool) × (Fin 1 → Bool) → ℂ) :
    succ waChan ψ τ = ∑ z : Bool × Fin 3, Complex.normSq (∑ o : (Fin 1 → Bool) × (Fin 1 → Bool),
      star (τ o) * ∑ a : Fin 1 → Bool, waV (o, z) a * ψ a) := rfl

lemma wa_adv : wiesnerAdv waChan = 3 / 4 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [wiesnerAdv, avgR, wa_succ, waV, twoCopies, wNote, Fintype.sum_prod_type,
    wa_sum_fin1, Fintype.sum_bool, Fin.sum_univ_three, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const,
    Finset.univ_unique, Finset.prod_singleton, wQubit, waCoef]
  simp
  simp only [div_eq_mul_inv]
  apply Complex.ofReal_injective
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, h2]; norm_num
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_mul, map_add, map_inv₀, map_neg, map_one,
    Complex.conj_ofReal, map_ofNat]
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = s at hs2 ⊢
  have h6 : s ^ 6 = 1 / 8 := by
    have : s ^ 6 = (s * s) ^ 3 := by ring
    rw [this, hs2]; norm_num
  linear_combination 3 * h6

end CityQMoney

open CityQMoney CityPRS in
theorem solution :
    ∃ Φ : Channel (Fin 1 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)),
      Φ.IsValid ∧ wiesnerAdv Φ = 3 / 4 :=
  ⟨waChan, wa_valid, wa_adv⟩

#print axioms solution
