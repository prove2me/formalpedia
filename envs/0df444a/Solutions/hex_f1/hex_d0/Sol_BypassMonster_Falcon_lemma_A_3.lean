-- Prove2me | solution 1 for BypassMonster.Falcon.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:34:32.192162+00:00
-- url     : https://prove2.me/submissions/9b3e000d-b173-4805-843f-2948b4033dbd

import Mathlib
import Definitions.hex_d4.hex_89.Def_BypassMonster_Falcon_Model
import Definitions.hex_6a.hex_06.Def_BypassMonster_Falcon_Analysis

open BypassMonster.Falcon

namespace BypassMonsterA3Aux

lemma igw_sum {K : ℕ} (γ : ℝ) (amax : (Fin K → ℝ) → Fin K) (g : Fin K → ℝ) :
    ∑ a, igw γ amax g a = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (amax g))]
  unfold igw
  rw [if_pos rfl, Finset.sum_congr rfl (fun b hb => if_neg (Finset.ne_of_mem_erase hb))]
  ring

lemma term_le {K : ℕ} [NeZero K] (γ : ℝ) (hγ : 0 ≤ γ) (g : Fin K → ℝ) (c : ℝ)
    (hc : ∀ b, g b ≤ c) (b : Fin K) :
    0 ≤ 1 / ((K : ℝ) + γ * (c - g b)) ∧ 1 / ((K : ℝ) + γ * (c - g b)) ≤ 1 / (K : ℝ) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
  have hd : 0 ≤ γ * (c - g b) := mul_nonneg hγ (sub_nonneg.mpr (hc b))
  refine ⟨by positivity, ?_⟩
  exact one_div_le_one_div_of_le hK (by linarith)

lemma igw_nonneg {K : ℕ} [NeZero K] (γ : ℝ) (hγ : 0 ≤ γ) (amax : (Fin K → ℝ) → Fin K)
    (g : Fin K → ℝ) (hmax : ∀ a, g a ≤ g (amax g)) (a : Fin K) : 0 ≤ igw γ amax g a := by
  unfold igw
  split_ifs with ha
  · have hK : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
    have h1 : ∑ b ∈ Finset.univ.erase (amax g), 1 / ((K : ℝ) + γ * (g (amax g) - g b))
        ≤ ∑ b ∈ Finset.univ.erase (amax g), 1 / (K : ℝ) :=
      Finset.sum_le_sum (fun b _ => (term_le γ hγ g _ hmax b).2)
    have h2 : ∑ b ∈ Finset.univ.erase (amax g), 1 / (K : ℝ) ≤ 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hK]
      exact_mod_cast Nat.sub_le K 1
    linarith
  · exact (term_le γ hγ g _ hmax a).1

lemma marg {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} (p : X → Fin K → ℝ)
    (hp : ∀ y, ∑ a, p y a = 1) (x : X) (h : Fin K → ℝ) :
    ∑ π : X → Fin K, (∏ y, p y (π y)) * h (π x) = ∑ a, p x a * h a := by
  have key := Fintype.prod_sum (fun y a => if y = x then p y a * h a else p y a)
  have lhs : ∏ y, ∑ a, (if y = x then p y a * h a else p y a) = ∑ a, p x a * h a := by
    rw [Finset.prod_congr rfl (fun y _ => (show ∑ a, (if y = x then p y a * h a else p y a)
        = if y = x then ∑ a, p x a * h a else 1 by
          split_ifs with hy
          · subst hy; rfl
          · exact hp y))]
    simp
  rw [← lhs, key]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.prod_congr rfl (fun y _ => (show (if y = x then p y (π y) * h (π y) else p y (π y))
        = p y (π y) * (if y = x then h (π x) else 1) by
          split_ifs with hy
          · subst hy; rfl
          · ring)), Finset.prod_mul_distrib]
  simp

end BypassMonsterA3Aux

open BypassMonsterA3Aux in
theorem solution
    {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} [NeZero K]
    (A : BypassMonster.Falcon.Params X K) (hamax : ∀ (g : Fin K → ℝ) (a : Fin K), g a ≤ g (A.amax g))
    (m : ℕ) (hm : 1 ≤ m) (ω : BypassMonster.Falcon.Params.Omega X K) :
    BypassMonster.Falcon.IsSelKernel (A.pm m ω) ∧
    ((∀ π : X → Fin K, 0 ≤ A.Qm m ω π) ∧ ∑ π : X → Fin K, A.Qm m ω π = 1) ∧
    ∀ (a : Fin K) (x : X), A.pm m ω x a = ∑ π : X → Fin K, if π x = a then A.Qm m ω π else 0 := by
  have hγ : 0 ≤ A.gamma m := by
    unfold BypassMonster.Falcon.Params.gamma
    split_ifs
    · norm_num
    · positivity
  have hnn : ∀ x a, 0 ≤ A.pm m ω x a := fun x a =>
    igw_nonneg _ hγ _ _ (hamax _) a
  have hp : ∀ y, ∑ a, A.pm m ω y a = 1 := fun y => igw_sum _ _ _
  refine ⟨⟨hnn, hp⟩, ⟨fun π => ?_, ?_⟩, fun a x => ?_⟩
  · unfold BypassMonster.Falcon.Params.Qm
    exact Finset.prod_nonneg (fun y _ => hnn y (π y))
  · unfold BypassMonster.Falcon.Params.Qm
    rw [← Fintype.prod_sum]
    simp [hp]
  · have := marg (A.pm m ω) hp x (fun b => if b = a then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← this]
    unfold BypassMonster.Falcon.Params.Qm
    rfl
