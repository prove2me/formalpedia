-- Prove2me | solution 1 for IDPDilation.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:43:41.333842+00:00
-- url     : https://prove2.me/submissions/3e1c37ec-bf39-4fb9-aafb-4fb78e45cf88

import Mathlib
import Theorems.hex_87.hex_23.Thm_IDPDilation_lemma_25
import Theorems.hex_7c.hex_c7.Thm_GraverBound_balance_solutions
open Matrix
namespace IDPDilation.L14Aux

theorem fiber_split {ℓ k : ℕ} {K : Type} [Fintype K] [DecidableEq K] (f : Fin ℓ → K)
    (c : Fin k → K → ℕ)
    (hc : ∀ κ, ∑ j, c j κ = (Finset.univ.filter (fun l => f l = κ)).card) :
    ∃ σ : Fin ℓ → Fin k, ∀ j (g : K → ℤ),
      ∑ l ∈ Finset.univ.filter (fun l => σ l = j), g (f l) = ∑ κ, (c j κ : ℤ) * g κ := by
  have hcard : ∀ κ, Fintype.card {l // f l = κ} = Fintype.card (Σ j, Fin (c j κ)) := by
    intro κ
    rw [Fintype.card_subtype, Fintype.card_sigma]
    simp [hc]
  let e : ∀ κ, {l // f l = κ} ≃ Σ j, Fin (c j κ) := fun κ => Fintype.equivOfCardEq (hcard κ)
  obtain ⟨E, hf⟩ : ∃ E : (Σ κ, Σ j, Fin (c j κ)) ≃ Fin ℓ, ∀ p, f (E p) = p.1 :=
    ⟨(Equiv.sigmaCongrRight e).symm.trans (Equiv.sigmaFiberEquiv f),
      fun p => ((e p.1).symm p.2).2⟩
  refine ⟨fun l => (E.symm l).2.1, ?_⟩
  intro j g
  rw [Finset.sum_filter, ← E.sum_comp]
  have hpt : ∀ p, (if (E.symm (E p)).2.1 = j then g (f (E p)) else 0) =
      if p.2.1 = j then g p.1 else 0 := by
    intro p; rw [E.symm_apply_apply, hf]
  rw [Finset.sum_congr rfl (fun p _ => hpt p)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun κ _ => ?_)
  rw [Fintype.sum_sigma]
  simp

theorem floor_bound (ℓ : ℕ) (hℓ : 0 < ℓ) (U : ℕ) (v w : ℤ)
    (h : |(ℓ : ℤ) * w - v| ≤ (ℓ : ℤ) * U) :
    -(U : ℤ) ≤ w + (-v) / ℓ ∧ w + (-v) / ℓ ≤ U := by
  have hl : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h1 := Int.mul_ediv_add_emod (-v) (ℓ : ℤ)
  have h2 := Int.emod_nonneg (-v) (ne_of_gt hl)
  have h3 := Int.emod_lt_of_pos (-v) hl
  rw [abs_le] at h
  set q := (-v) / (ℓ : ℤ)
  set m := (-v) % (ℓ : ℤ)
  constructor
  · by_contra hc
    push Not at hc
    have : (ℓ : ℤ) * (w + q) ≤ (ℓ : ℤ) * (-(U : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hl.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : (ℓ : ℤ) * ((U : ℤ) + 1) ≤ (ℓ : ℤ) * (w + q) :=
      mul_le_mul_of_nonneg_left (by omega) hl.le
    nlinarith

theorem sum_card_fiber {ℓ : ℕ} {K : Type} [Fintype K] [DecidableEq K] (f : Fin ℓ → K)
    (g : K → ℤ) :
    ∑ κ, ((Finset.univ.filter (fun l => f l = κ)).card : ℤ) * g κ = ∑ l, g (f l) := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun l => g (f l))]
  refine Finset.sum_congr rfl (fun κ _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => g κ) (fun l hl => by
    rw [(Finset.mem_filter.1 hl).2])]
  simp

end IDPDilation.L14Aux
open Matrix
namespace IDPDilation.L14Aux

theorem block_step {r s t : ℕ} (C : Matrix (Fin t) (Fin r) ℤ) (D : Matrix (Fin t) (Fin s) ℤ)
    (U N ℓ : ℕ)
    (hIDP : ∀ (b : Fin t → ℤ) (y : Fin r ⊕ Fin s → ℤ), 0 ≤ y →
        Matrix.fromCols C D *ᵥ y = ((ℓ * N : ℕ) : ℤ) • b →
        ∃ ys : Fin ℓ → Fin r ⊕ Fin s → ℤ,
          (∀ l, 0 ≤ ys l ∧ Matrix.fromCols C D *ᵥ ys l = (N : ℤ) • b) ∧ ∑ l, ys l = y)
    (hGr : ∀ (y : Fin r ⊕ Fin s → ℤ), Matrix.fromCols C D *ᵥ y = 0 →
        ∃ gs : List (Fin r ⊕ Fin s → ℤ),
          (∀ g ∈ gs, Matrix.fromCols C D *ᵥ g = 0 ∧
            (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = y)
    (b : Fin t → ℤ) (v : Fin r → ℤ) (x : Fin s → ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (h : C *ᵥ v + D *ᵥ x = ((ℓ * N : ℕ) : ℤ) • b) :
    ∃ (w : Fin ℓ → Fin r → ℤ) (y : Fin ℓ → Fin s → ℤ), (∀ l, 0 ≤ w l) ∧ (∀ l, 0 ≤ y l) ∧
      (∀ l, C *ᵥ w l + D *ᵥ y l = (N : ℤ) • b) ∧ ∑ l, w l = v ∧ ∑ l, y l = x ∧
      ∀ l a, |(ℓ : ℤ) * w l a - v a| ≤ (ℓ : ℤ) * U := by
  have hy0 : 0 ≤ Sum.elim v x := by
    intro c; cases c with
    | inl a => exact hv a
    | inr a => exact hx a
  obtain ⟨ys, hys, hsum⟩ := hIDP b (Sum.elim v x) hy0 (by rw [fromCols_mulVec_sumElim, h])
  obtain ⟨ys', hA', hsum', hbal, hlo⟩ := GraverBound.balance_solutions (Matrix.fromCols C D) U
    hGr ℓ ys ((N : ℤ) • b) (fun j => (hys j).2)
  have hnn : ∀ l, 0 ≤ ys' l := fun l c => hlo c 0 (fun i => (hys i).1 c) l
  have hS : ∀ c, ∑ l, ys' l c = Sum.elim v x c := by
    intro c; rw [← Finset.sum_apply, hsum', hsum]
  have hS0 : ∀ c, ∑ l, ys l c = Sum.elim v x c := by
    intro c; rw [← Finset.sum_apply, hsum]
  refine ⟨fun l a => ys' l (Sum.inl a), fun l a => ys' l (Sum.inr a), fun l a => hnn l _,
    fun l a => hnn l _, ?_, ?_, ?_, ?_⟩
  · intro l
    have := hA' l
    rw [fromCols_mulVec] at this
    exact this
  · ext a; rw [Finset.sum_apply]; exact hS (Sum.inl a)
  · ext a; rw [Finset.sum_apply]; exact hS (Sum.inr a)
  · intro l a
    have := hbal l (Sum.inl a)
    rw [hS0] at this
    exact this

end IDPDilation.L14Aux
open Matrix

theorem solution (r U N : ℕ) (hN : 0 < N) : ∃ M : ℕ, 0 < M ∧
    M ≤ (r + 1) * ((2 * U + 1) ^ r + 1) * 16 ^ (2 * ((r + 1) * U) ^ ((r + 1) ^ 2)) * N ∧
    ∀ (n : ℕ) (t s : Fin n → ℕ) (C : (i : Fin n) → Matrix (Fin (t i)) (Fin r) ℤ)
      (D : (i : Fin n) → Matrix (Fin (t i)) (Fin (s i)) ℤ),
      (∀ i (k : ℕ), 0 < k → ∀ (b : Fin (t i) → ℤ) (y : Fin r ⊕ Fin (s i) → ℤ), 0 ≤ y →
        Matrix.fromCols (C i) (D i) *ᵥ y = ((k * N : ℕ) : ℤ) • b →
        ∃ ys : Fin k → Fin r ⊕ Fin (s i) → ℤ,
          (∀ l, 0 ≤ ys l ∧ Matrix.fromCols (C i) (D i) *ᵥ ys l = (N : ℤ) • b) ∧ ∑ l, ys l = y) →
      (∀ i (y : Fin r ⊕ Fin (s i) → ℤ), Matrix.fromCols (C i) (D i) *ᵥ y = 0 →
        ∃ gs : List (Fin r ⊕ Fin (s i) → ℤ),
          (∀ g ∈ gs, Matrix.fromCols (C i) (D i) *ᵥ g = 0 ∧
            (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = y) →
      ∀ (k : ℕ), 0 < k → ∀ (b : (i : Fin n) → Fin (t i) → ℤ) (v : Fin r → ℤ)
        (x : (i : Fin n) → Fin (s i) → ℤ), 0 ≤ v → (∀ i, 0 ≤ x i) →
        (∀ i, C i *ᵥ v + D i *ᵥ x i = ((k * M : ℕ) : ℤ) • b i) →
        ∃ (vs : Fin k → Fin r → ℤ) (xs : Fin k → (i : Fin n) → Fin (s i) → ℤ),
          (∀ j, 0 ≤ vs j) ∧ (∀ j i, 0 ≤ xs j i) ∧
          (∀ j i, C i *ᵥ vs j + D i *ᵥ xs j i = (M : ℤ) • b i) ∧
          ∑ j, vs j = v ∧ ∀ i, ∑ j, xs j i = x i := by
  obtain ⟨N', hN'pos, hN'le, hsplit⟩ := IDPDilation.lemma_25 r U
  refine ⟨N' * N, Nat.mul_pos hN'pos hN, Nat.mul_le_mul_right N hN'le, ?_⟩
  intro n t s C D hIDP hGr k hk b v x hv hx hsys
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨Pi.single ⟨0, hk⟩ v, fun _ i => Fin.elim0 i, ?_, fun _ i => Fin.elim0 i,
      fun _ i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    · intro j
      by_cases h : j = ⟨0, hk⟩
      · subst h; simpa using hv
      · simp [h]
    · simp
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = k * N' := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓdef ▸ Nat.mul_pos hk hN'pos
  have hstep : ∀ i, ∃ (w : Fin ℓ → Fin r → ℤ) (y : Fin ℓ → Fin (s i) → ℤ), (∀ l, 0 ≤ w l) ∧
      (∀ l, 0 ≤ y l) ∧ (∀ l, C i *ᵥ w l + D i *ᵥ y l = (N : ℤ) • b i) ∧ ∑ l, w l = v ∧
      ∑ l, y l = x i ∧ ∀ l a, |(ℓ : ℤ) * w l a - v a| ≤ (ℓ : ℤ) * U := by
    intro i
    have hkk : k * (N' * N) = ℓ * N := by rw [hℓdef]; ring
    exact IDPDilation.L14Aux.block_step (C i) (D i) U N ℓ (hIDP i ℓ hℓ) (hGr i) (b i) v (x i)
      hv (hx i) (by rw [hsys i, hkk])
  choose w y hw hy hwy hsw hsy hbal using hstep
  obtain ⟨q, hqdef⟩ : ∃ q : Fin r → ℤ, q = fun a => (-v a) / ℓ := ⟨_, rfl⟩
  have hz : ∀ i l a, -(U : ℤ) ≤ w i l a + q a ∧ w i l a + q a ≤ U := by
    intro i l a
    rw [hqdef]
    exact IDPDilation.L14Aux.floor_bound ℓ hℓ U (v a) (w i l a) (hbal i l a)
  let κf : (i : Fin n) → Fin ℓ → Fin r → Fin (2 * U + 1) := fun i l a =>
    ⟨(w i l a + q a + U).toNat, by have := hz i l a; omega⟩
  have hκ : ∀ i l a, (((κf i l a : ℕ) : ℤ)) - U = w i l a + q a := by
    intro i l a
    have := hz i l a
    simp only [κf]
    omega
  have hswa : ∀ i a, ∑ l, w i l a = v a := by
    intro i a; rw [← Finset.sum_apply, hsw i]
  obtain ⟨bs, hbs⟩ := hsplit k (fun a => v a + ℓ * q a)
  have hdec : ∀ i, ∃ xs : Fin k → (Fin r → Fin (2 * U + 1)) → ℕ,
      (∀ κ, ∑ j, xs j κ = (Finset.univ.filter (fun l => κf i l = κ)).card) ∧
      ∀ j, ∑ κ, xs j κ = N' ∧ ∀ a, ∑ κ, (xs j κ : ℤ) * ((κ a : ℤ) - U) = bs j a := by
    intro i
    refine hbs (fun κ => (Finset.univ.filter (fun l => κf i l = κ)).card) ?_ ?_
    · rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, hℓdef]
    · intro a
      have := IDPDilation.L14Aux.sum_card_fiber (κf i) (fun κ => (κ a : ℤ) - U)
      rw [this]
      simp only [hκ, Finset.sum_add_distrib, hswa, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  choose xs hxs1 hxs2 using hdec
  have hσ : ∀ i, ∃ σ : Fin ℓ → Fin k, ∀ j (g : (Fin r → Fin (2 * U + 1)) → ℤ),
      ∑ l ∈ Finset.univ.filter (fun l => σ l = j), g (κf i l) = ∑ κ, (xs i j κ : ℤ) * g κ :=
    fun i => IDPDilation.L14Aux.fiber_split (κf i) (xs i) (hxs1 i)
  choose σ hσ using hσ
  have hkey : ∀ i j a, ∑ l ∈ Finset.univ.filter (fun l => σ i l = j), w i l a =
      bs j a - N' * q a := by
    intro i j a
    have h1 := hσ i j (fun κ => ((κ a : ℤ) - U) - q a)
    have h2 : ∀ l, w i l a = (((κf i l a : ℕ) : ℤ) - U) - q a := by
      intro l; rw [hκ]; ring
    simp only [h2]
    rw [h1, Finset.sum_congr rfl (fun κ _ => mul_sub (xs i j κ : ℤ) _ (q a)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, (hxs2 i j).2 a]
    rw [show ∑ κ, (xs i j κ : ℤ) = N' by exact_mod_cast (hxs2 i j).1]
  have hcard : ∀ i j, ((Finset.univ.filter (fun l => σ i l = j)).card : ℤ) = N' := by
    intro i j
    have h1 := hσ i j (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [h1]; exact_mod_cast (hxs2 i j).1
  have hvsum : ∀ i j, (fun a => bs j a - N' * q a) =
      ∑ l ∈ Finset.univ.filter (fun l => σ i l = j), w i l := by
    intro i j; ext a; rw [Finset.sum_apply, hkey]
  have hxsum : ∀ i j, (fun c => ∑ l ∈ Finset.univ.filter (fun l => σ i l = j), y i l c) =
      ∑ l ∈ Finset.univ.filter (fun l => σ i l = j), y i l := by
    intro i j; ext c; rw [Finset.sum_apply]
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨fun j a => bs j a - N' * q a,
    fun j i c => ∑ l ∈ Finset.univ.filter (fun l => σ i l = j), y i l c, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a
    show (0 : ℤ) ≤ bs j a - N' * q a
    rw [← hkey i0 j a]
    exact Finset.sum_nonneg (fun l _ => hw i0 l a)
  · intro j i c
    exact Finset.sum_nonneg (fun l _ => hy i l c)
  · intro j i
    beta_reduce
    rw [hvsum i j, hxsum i j, Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun l _ => hwy i l), Finset.sum_const]
    ext c
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_smul_eq_nsmul ℤ, smul_eq_mul, hcard]
    push_cast; ring
  · ext a
    rw [Finset.sum_apply]
    simp only [← hkey i0 _ a]
    rw [Finset.sum_fiberwise Finset.univ (σ i0) (fun l => w i0 l a), hswa]
  · intro i
    ext c
    rw [Finset.sum_apply]
    rw [Finset.sum_fiberwise Finset.univ (σ i) (fun l => y i l c), ← Finset.sum_apply, hsy i]
