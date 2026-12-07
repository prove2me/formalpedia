-- Prove2me | solution 1 for MatchVec3.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:32:02.371359+00:00
-- url     : https://prove2.me/submissions/66d4dd80-5f72-4330-8b29-0650cbcff2e1

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily

set_option autoImplicit false

namespace MatchVec3

lemma image_mul_card_ge {p a : ℕ} (hp : p.Prime) (γ : ZMod (p ^ a)) (hγ : γ ≠ 0) :
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    p ≤ (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set f : ZMod (p ^ a) →+ ZMod (p ^ a) := AddMonoidHom.mulLeft γ
  have h1 : Nat.card f.range ∣ Nat.card (ZMod (p ^ a)) := AddSubgroup.card_addSubgroup_dvd_card _
  rw [Nat.card_zmod] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have h2 : Nat.card f.range = (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
    classical
    rw [← SetLike.coe_sort_coe, Nat.card_eq_card_toFinset]
    congr 1
    ext y
    rw [Set.mem_toFinset, Finset.mem_image]
    simp [f]
  have h3 : 1 < (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
    rw [Finset.one_lt_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, by simp, by simp⟩, γ, Finset.mem_image.mpr ⟨1, by simp, by simp⟩, fun h => hγ h.symm⟩
  rw [← h2, hk] at h3 ⊢
  have hk0 : k ≠ 0 := by rintro rfl; simp at h3
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)

theorem lemma_2_2' {p a n T : ℕ} (hp : p.Prime) (γ : ZMod (p ^ a)) (hγ : γ ≠ 0)
    (U V : Fin T → Fin n → ZMod (p ^ a)) (hfam : IsMVFamily U V)
    (hoff : ∀ i j, i ≠ j → U i ⬝ᵥ V j = γ) :
    T ≤ a * n + 1 := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases T with _ | T'
  · omega
  set w : Fin T' → Fin n → ZMod (p ^ a) := fun i => U i.succ - U 0 with hw
  have hwv : ∀ i j : Fin T', w i ⬝ᵥ V j.succ = if i = j then -γ else 0 := by
    intro i j
    rw [hw]
    simp only [sub_dotProduct]
    rw [hoff 0 j.succ (Fin.succ_ne_zero j).symm]
    by_cases hij : i = j
    · subst hij; rw [hfam.1, if_pos rfl]; ring
    · rw [hoff _ _ (fun h => hij (Fin.succ_injective _ h)), if_neg hij, sub_self]
  let L : (Fin T' → ZMod (p ^ a)) → (Fin n → ZMod (p ^ a)) := fun c => ∑ i, c i • w i
  let G : (Fin n → ZMod (p ^ a)) → (Fin T' → ZMod (p ^ a)) := fun x j => -(x ⬝ᵥ V j.succ)
  let Φ : (Fin T' → ZMod (p ^ a)) → (Fin T' → ZMod (p ^ a)) := fun c j => γ * c j
  have hΦ : ∀ c, Φ c = G (L c) := by
    intro c
    funext j
    simp only [Φ, G, L, sum_dotProduct, smul_dotProduct, hwv, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hS := image_mul_card_ge hp γ hγ
  set S := Finset.univ.image fun x : ZMod (p ^ a) => γ * x
  have himg : Finset.univ.image Φ = Fintype.piFinset fun _ => S := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨c, rfl⟩ j
      exact ⟨c j, rfl⟩
    · intro h
      choose c hc using h
      exact ⟨c, funext hc⟩
  have hcard1 : (Finset.univ.image Φ).card = S.card ^ T' := by
    rw [himg, Fintype.card_piFinset]; simp
  have hcard2 : (Finset.univ.image Φ).card ≤ (p ^ a) ^ n := by
    have e1 : Finset.univ.image Φ ⊆ (Finset.univ.image L).image G := by
      intro f hf
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨c, rfl⟩ := hf
      exact ⟨L c, ⟨c, rfl⟩, (hΦ c).symm⟩
    calc (Finset.univ.image Φ).card ≤ ((Finset.univ.image L).image G).card := Finset.card_le_card e1
      _ ≤ (Finset.univ.image L).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n → ZMod (p ^ a))).card := Finset.card_le_univ _
      _ = (p ^ a) ^ n := by simp
  have h3 : p ^ T' ≤ p ^ (a * n) := by
    calc p ^ T' ≤ S.card ^ T' := Nat.pow_le_pow_left hS _
      _ ≤ (p ^ a) ^ n := hcard1 ▸ hcard2
      _ = p ^ (a * n) := (pow_mul p a n).symm
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp h3
  omega

end MatchVec3

open MatchVec3 in
theorem solution {p a n T : ℕ} (hp : p.Prime) (γ : ZMod (p ^ a)) (hγ : γ ≠ 0)
    (U V : Fin T → Fin n → ZMod (p ^ a)) (hfam : IsMVFamily U V)
    (hoff : ∀ i j, i ≠ j → U i ⬝ᵥ V j = γ) :
    T ≤ a * n + 1 :=
  lemma_2_2' hp γ hγ U V hfam hoff

#print axioms solution
