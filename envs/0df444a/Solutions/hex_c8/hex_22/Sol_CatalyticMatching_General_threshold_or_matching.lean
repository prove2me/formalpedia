-- Prove2me | solution 1 for CatalyticMatching.General.threshold_or_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:29.97002+00:00
-- url     : https://prove2.me/submissions/37c0e686-2548-4108-be3c-cea9a9956073

import Definitions.hex_ee.hex_00.Def_CatalyticMatching_General_WeightedPfaffian
namespace CatalyticMatching.Impl
def pfaff {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A => ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * A 0 j.succ *
      pfaff n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
def pfS {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (X : Finset (Fin n)) : R :=
  pfaff X.card (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k))
def IsAlt {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
set_option linter.unusedVariables false
theorem pfaff_zero (A : Matrix (Fin 0) (Fin 0) R) : pfaff 0 A = 1 := rfl
theorem pfaff_one (A : Matrix (Fin 1) (Fin 1) R) : pfaff 1 A = 0 := rfl
theorem pfaff_succ_succ (n : ℕ) (A : Matrix (Fin (n+2)) (Fin (n+2)) R) :
    pfaff (n+2) A = ∑ j : Fin (n+1), (-1 : R) ^ (j : ℕ) * A 0 j.succ *
      pfaff n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)) := rfl
theorem isAlt_submatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : IsAlt A) (g : Fin m → Fin n) :
    IsAlt (A.submatrix g g) :=
  ⟨fun i => h.1 _, fun i j => h.2 _ _⟩
theorem pfaff_map' {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), pfaff n (A.map f) = f (pfaff n A)
  | 0, A => by simp [pfaff_zero]
  | 1, A => by simp [pfaff_one]
  | n+2, A => by
    rw [pfaff_succ_succ, pfaff_succ_succ, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := pfaff_map' f n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
    rw [show (A.map f).submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)
      = (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)).map f from rfl,
      this]
    simp [map_mul, map_pow, map_neg]
theorem pfaff_odd : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), n % 2 = 1 → pfaff n A = 0
  | 0, _, h => by simp at h
  | 1, _, _ => rfl
  | n+2, A, h => by
    rw [pfaff_succ_succ]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [pfaff_odd n _ (by omega), mul_zero]
theorem pfaff_double (k : ℕ) (B : Matrix (Fin (k+2+2)) (Fin (k+2+2)) R) :
    pfaff (k+2+2) B = B 0 1 * pfaff (k+2) (B.submatrix (fun t => t.succ.succ) (fun t => t.succ.succ)) +
      ∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * B 0 p.succ.succ *
        B 1 (p.succAbove m).succ.succ *
        pfaff k (B.submatrix (fun t => (p.succAbove (m.succAbove t)).succ.succ)
          (fun t => (p.succAbove (m.succAbove t)).succ.succ)) := by
  rw [pfaff_succ_succ, Fin.sum_univ_succ]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [pfaff_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ]
    rw [Matrix.submatrix_submatrix]
    simp only [Function.comp_def, Fin.succ_succAbove_succ, Fin.succ_zero_eq_one, pow_add]
    ring
def idx {k : ℕ} (p q : Fin (k+2)) : Fin (k+1) :=
  if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
theorem idx_succAbove {k : ℕ} (p : Fin (k+2)) (m : Fin (k+1)) : idx p (p.succAbove m) = m := by
  unfold idx
  by_cases h : m.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [dif_pos (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
    have : ¬ (m.succ.val < p.val) := by
      simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at h; simp; omega
    rw [dif_neg this]; ext; simp
theorem succAbove_idx {k : ℕ} (p q : Fin (k+2)) (h : q ≠ p) : p.succAbove (idx p q) = q := by
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq h
  rw [idx_succAbove]
theorem idx_sign {k : ℕ} (p q : Fin (k+2)) (h : p ≠ q) :
    (-1 : R) ^ ((q:ℕ) + 1 + (idx q p : ℕ)) = -(-1 : R) ^ ((p:ℕ) + 1 + (idx p q : ℕ)) := by
  unfold idx
  have hpq : p.val ≠ q.val := fun e => h (Fin.ext e)
  by_cases h1 : q.val < p.val
  · rw [dif_pos h1, dif_neg (by omega)]
    simp only
    obtain ⟨p', hp'⟩ : ∃ p', p.val = p' + 1 := ⟨p.val - 1, by omega⟩
    rw [hp', show p' + 1 - 1 = p' by omega, show p' + 1 + 1 + q.val = (q.val + 1 + p') + 1 by ring,
      pow_succ]; ring
  · rw [dif_neg h1, dif_pos (by omega)]
    simp only
    obtain ⟨q', hq'⟩ : ∃ q', q.val = q' + 1 := ⟨q.val - 1, by omega⟩
    rw [hq', show q' + 1 - 1 = q' by omega, show q' + 1 + 1 + p.val = (p.val + 1 + q') + 1 by ring,
      pow_succ]; ring
theorem idx_symm {k : ℕ} (p q : Fin (k+2)) (h : p ≠ q) (t : Fin k) :
    p.succAbove ((idx p q).succAbove t) = q.succAbove ((idx q p).succAbove t) := by
  have key : ∀ (a b : Fin (k+2)), a ≠ b → ∀ x, x ∈ Set.range (fun t => a.succAbove ((idx a b).succAbove t))
      ↔ x ≠ a ∧ x ≠ b := by
    intro a b hab x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Fin.succAbove_ne _ _, fun e => ?_⟩
      have h2 := succAbove_idx a b (Ne.symm hab)
      have e2 : a.succAbove ((idx a b).succAbove t) = a.succAbove (idx a b) := e.trans h2.symm
      exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective e2)
    · rintro ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq h1
      have hy : y ≠ idx a b := by
        intro e; apply h2; rw [e, succAbove_idx a b (Ne.symm hab)]
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
      exact ⟨z, rfl⟩
  have hf : StrictMono (fun t => p.succAbove ((idx p q).succAbove t)) :=
    (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
  have hg : StrictMono (fun t => q.succAbove ((idx q p).succAbove t)) :=
    (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
  have hr : Set.range (fun t => p.succAbove ((idx p q).succAbove t)) =
      Set.range (fun t => q.succAbove ((idx q p).succAbove t)) := by
    ext x; rw [key p q h, key q p (Ne.symm h)]; tauto
  exact congrFun ((hf.range_inj hg).1 hr) t
theorem sum_succAbove_pairs {k : ℕ} (H : Fin (k+2) → Fin (k+2) → R) :
    ∑ p : Fin (k+2), ∑ m : Fin (k+1), H p (p.succAbove m) =
      ∑ p : Fin (k+2), ∑ q : Fin (k+2), (if p = q then 0 else H p q) := by
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fin.sum_univ_succAbove _ p, if_pos rfl, zero_add]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [if_neg (Fin.succAbove_ne p m).symm]
theorem pair_antisym {k : ℕ} (u v : Fin (k+2) → R) (Q : Fin (k+2) → Fin (k+1) → R)
    (hQ : ∀ p q, p ≠ q → Q p (idx p q) = Q q (idx q p)) :
    ∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * u p * v (p.succAbove m) * Q p m =
      -∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * v p * u (p.succAbove m) * Q p m := by
  have e1 := sum_succAbove_pairs (R := R)
    (fun p q => (-1:R) ^ ((p:ℕ)+1+(idx p q:ℕ)) * u p * v q * Q p (idx p q))
  have e2 := sum_succAbove_pairs (R := R)
    (fun p q => (-1:R) ^ ((p:ℕ)+1+(idx p q:ℕ)) * v p * u q * Q p (idx p q))
  simp only [idx_succAbove] at e1 e2
  rw [e1, e2, Finset.sum_comm (f := fun p q => if p = q then (0:R) else _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases hpq : p = q
  · simp [hpq]
  · rw [if_neg hpq, if_neg (Ne.symm hpq), idx_sign q p (Ne.symm hpq), hQ q p (Ne.symm hpq)]
    ring
theorem pfaff_swap01 (k : ℕ) (B : Matrix (Fin (k+2)) (Fin (k+2)) R) (hB : IsAlt B) :
    pfaff (k+2) (B.submatrix (swap 0 1) (swap 0 1)) = -pfaff (k+2) B := by
  rcases k with _ | _ | k
  · simp [pfaff_succ_succ, pfaff_zero, swap_apply_left, swap_apply_right, hB.2 0 1]
  · rw [pfaff_odd 3 _ rfl, pfaff_odd 3 _ rfl, neg_zero]
  · have hs : ∀ t : Fin (k+2), swap (0 : Fin (k+2+2)) 1 t.succ.succ = t.succ.succ := fun t =>
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by rw [← Fin.succ_zero_eq_one]; exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e))
    rw [pfaff_double, pfaff_double]
    simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hs,
      swap_apply_left, swap_apply_right]
    rw [hB.2 0 1, pair_antisym (fun p => B 0 p.succ.succ) (fun p => B 1 p.succ.succ)
      (fun p m => pfaff k (B.submatrix (fun t => (p.succAbove (m.succAbove t)).succ.succ)
          (fun t => (p.succAbove (m.succAbove t)).succ.succ)))]
    · ring
    · intro p q hpq
      simp only [idx_symm p q hpq]
theorem adj1 {n : ℕ} (i : Fin n) (k : Fin n) :
    swap i.castSucc i.succ (i.succ.succAbove k) = i.castSucc.succAbove k := by
  rcases lt_trichotomy k i with h | h | h
  · have h1 : k.castSucc < i.succ := by rw [Fin.lt_def] at *; simp; omega
    have h2 : k.castSucc < i.castSucc := by rw [Fin.lt_def] at *; simp; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    apply swap_apply_of_ne_of_ne <;> (intro e; rw [Fin.ext_iff] at e; simp at e; rw [Fin.lt_def] at h; omega)
  · subst h
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp),
      Fin.succAbove_of_le_castSucc _ _ le_rfl, swap_apply_left]
  · have h1 : i.succ ≤ k.castSucc := by rw [Fin.lt_def] at h; rw [Fin.le_def]; simp; omega
    have h2 : i.castSucc ≤ k.castSucc := by rw [Fin.lt_def] at h; rw [Fin.le_def]; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    apply swap_apply_of_ne_of_ne <;> (intro e; rw [Fin.ext_iff] at e; simp at e; rw [Fin.lt_def] at h; omega)
theorem adj2 {n : ℕ} (i : Fin n) (k : Fin n) :
    swap i.castSucc i.succ (i.castSucc.succAbove k) = i.succ.succAbove k := by
  rw [← adj1, swap_apply_self]
theorem idx_injective {k : ℕ} (p : Fin (k+2)) {x y : Fin (k+2)} (hx : x ≠ p) (hy : y ≠ p)
    (h : idx p x = idx p y) : x = y := by
  rw [← succAbove_idx p x hx, ← succAbove_idx p y hy, h]
theorem swap_succAbove {k : ℕ} (p x y : Fin (k+2)) (hx : x ≠ p) (hy : y ≠ p) (t : Fin (k+1)) :
    swap x y (p.succAbove t) = p.succAbove (swap (idx p x) (idx p y) t) := by
  conv_lhs => rw [← succAbove_idx p x hx, ← succAbove_idx p y hy]
  exact (Fin.succAbove_right_injective).swap_apply _ _ _
omit [CommRing R] in
theorem pfaff_mul_perm {n : ℕ} [Mul R] (σ τ : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    M.submatrix (σ * τ) (σ * τ) = (M.submatrix σ σ).submatrix τ τ := by
  rw [Matrix.submatrix_submatrix]; rfl
theorem pfaff_perm : ∀ (n : ℕ) (σ : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R), IsAlt M →
    pfaff n (M.submatrix σ σ) = (Perm.sign σ : ℤ) * pfaff n M
  | 0, σ, M, _ => by simp [pfaff_zero, Subsingleton.elim σ 1]
  | 1, σ, M, _ => by simp [pfaff_one]
  | n+2, σ, M, hM => by
    have IH := pfaff_perm n
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin (n+1) => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction generalizing M with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [pfaff_swap01 n M hM]; simp
      · 
        set τ' : Perm (Fin (n+1)) := swap i.castSucc i.succ with hτ'
        have hτ0 : swap i.succ.castSucc i.succ.succ (0 : Fin (n+2)) = 0 :=
          swap_apply_of_ne_of_ne (by rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm)
            (Fin.succ_ne_zero _).symm
        have hτs : ∀ j : Fin (n+1), swap i.succ.castSucc i.succ.succ j.succ = (τ' j).succ := by
          intro j; rw [← Fin.succ_castSucc]; exact (Fin.succ_injective _).swap_apply _ _ _
        rw [pfaff_succ_succ, pfaff_succ_succ]
        simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hτ0, hτs]
        rw [← Equiv.sum_comp τ']
        simp only [hτ', swap_apply_self]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h1 : j = i.castSucc
        · subst h1
          simp only [swap_apply_left, adj1, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        by_cases h2 : j = i.succ
        · subst h2
          simp only [swap_apply_right, adj2, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        rw [swap_apply_of_ne_of_ne h1 h2]
        cases n with
        | zero => exact i.elim0
        | succ n =>
        have hne : idx j i.castSucc ≠ idx j i.succ := fun e =>
          (Fin.castSucc_lt_succ (i := i)).ne (idx_injective j (Ne.symm h1) (Ne.symm h2) e)
        simp only [swap_succAbove j _ _ (Ne.symm h1) (Ne.symm h2)]
        have := IH (swap (idx j i.castSucc) (idx j i.succ))
          (M.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
          (isAlt_submatrix hM _)
        rw [Matrix.submatrix_submatrix, Perm.sign_swap hne] at this
        simp only [Function.comp_def] at this
        rw [this]; push_cast; ring
    | one => simp
    | mul x y _ _ hx hy =>
      rw [pfaff_mul_perm, hy _ (isAlt_submatrix hM _), hx _ hM, Perm.sign_mul]
      push_cast; ring
end
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
theorem pfaff_row (m : ℕ) (N : Matrix (Fin (m+2)) (Fin (m+2)) R) (hN : IsAlt N) (r : Fin (m+2)) :
    pfaff (m+2) N = ∑ j : Fin (m+1), (-1:R) ^ ((r:ℕ) + (j:ℕ)) * N r (r.succAbove j) *
      pfaff m (N.submatrix (fun t => r.succAbove (j.succAbove t)) (fun t => r.succAbove (j.succAbove t))) := by
  have h := pfaff_perm (m+2) (Fin.cycleRange r).symm N hN
  rw [Perm.sign_symm, Fin.sign_cycleRange, pfaff_succ_succ] at h
  simp only [Matrix.submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ,
    Matrix.submatrix_submatrix, Function.comp_def] at h
  have hs : ((((-1 : ℤˣ) ^ (r:ℕ) : ℤˣ) : ℤ) : R) = (-1 : R) ^ (r:ℕ) := by push_cast; simp
  rw [hs] at h
  have e : pfaff (m+2) N = (-1 : R) ^ (r:ℕ) * ((-1 : R) ^ (r:ℕ) * pfaff (m+2) N) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [e, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_add]; ring
theorem pfS_eq_of {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (X : Finset (Fin n)) {m : ℕ} (h : X.card = m)
    (f : Fin m → Fin n) (hf : ∀ t, f t ∈ X) (hm : StrictMono f) :
    pfS A X = pfaff m (A.submatrix f f) := by
  have key : ∀ (c : ℕ) (hc : X.card = c),
      pfS A X = pfaff c (A.submatrix (X.orderEmbOfFin hc) (X.orderEmbOfFin hc)) := by
    rintro c rfl; rfl
  rw [key m h, ← Finset.orderEmbOfFin_unique h hf hm]
theorem pfS_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : pfS A ∅ = 1 := by
  rw [pfS_eq_of A ∅ (Finset.card_empty) (Fin.elim0) (fun t => t.elim0) (fun a => a.elim0)]; rfl
theorem pfS_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : pfS A Finset.univ = pfaff n A := by
  rw [pfS_eq_of A univ (Finset.card_fin n) id (fun t => Finset.mem_univ _) strictMono_id,
    Matrix.submatrix_id_id]
end
theorem pfS_expand {n : ℕ} (X : Finset (Fin n)) (x : Fin n) (hx : x ∈ X) :
    ∃ ε : Fin n → ℤ, (∀ y, ε y = 1 ∨ ε y = -1) ∧
      ∀ {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R), IsAlt A →
        pfS A X = ∑ y ∈ X.erase x, (ε y : R) * A x y * pfS A ((X.erase x).erase y) := by
  rcases hc : X.card with _ | _ | m
  · exact absurd hc (Finset.card_ne_zero_of_mem hx)
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun A _ => ?_⟩
    have h1 : X.erase x = ∅ := by rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hx, hc]
    rw [h1, Finset.sum_empty, pfS_eq_of A X hc (X.orderEmbOfFin hc)
      (fun t => Finset.orderEmbOfFin_mem _ _ _) (X.orderEmbOfFin hc).strictMono]
    rfl
  · set e := X.orderEmbOfFin hc with he
    obtain ⟨r, hr⟩ : ∃ r, e r = x := by
      have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
      exact this
    have hc' : (X.erase x).card = m+1 := by rw [Finset.card_erase_of_mem hx, hc]; rfl
    have hmem : ∀ j, e (r.succAbove j) ∈ X.erase x := fun j =>
      Finset.mem_erase.2 ⟨by rw [← hr]; exact e.injective.ne (Fin.succAbove_ne r j),
        Finset.orderEmbOfFin_mem _ _ _⟩
    have he' : ∀ j, (X.erase x).orderEmbOfFin hc' j = e (r.succAbove j) := by
      have := Finset.orderEmbOfFin_unique hc' (f := fun j => e (r.succAbove j)) hmem
        (e.strictMono.comp (Fin.strictMono_succAbove r))
      intro j; exact (congrFun this j).symm
    refine ⟨fun y => if hy : y ∈ X.erase x then
      (-1) ^ ((r:ℕ) + (((X.erase x).orderIsoOfFin hc').symm ⟨y, hy⟩ : ℕ)) else 1, ?_, ?_⟩
    · intro y
      dsimp only
      split_ifs
      · exact neg_one_pow_eq_or ℤ _
      · left; rfl
    · intro R _ A hA
      rw [pfS_eq_of A X hc e (fun t => Finset.orderEmbOfFin_mem _ _ _) e.strictMono,
        pfaff_row m _ (isAlt_submatrix hA _) r]
      rw [← Finset.sum_coe_sort (X.erase x)]
      rw [← ((X.erase x).orderIsoOfFin hc').toEquiv.sum_comp]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hiso : (((X.erase x).orderIsoOfFin hc' j : X.erase x) : Fin n) = e (r.succAbove j) := by
        rw [Finset.coe_orderIsoOfFin_apply, he']
      have hte : ((X.erase x).orderIsoOfFin hc').toEquiv j = (X.erase x).orderIsoOfFin hc' j := rfl
      rw [hte]
      beta_reduce
      rw [dif_pos (((X.erase x).orderIsoOfFin hc') j).2]
      simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
      have hc2 : ((X.erase x).erase (e (r.succAbove j))).card = m := by
        rw [Finset.card_erase_of_mem (hmem j), hc']; rfl
      rw [hiso, pfS_eq_of A _ hc2 (fun t => e (r.succAbove (j.succAbove t)))
        (fun t => Finset.mem_erase.2 ⟨e.injective.ne
          (Fin.succAbove_right_injective.ne (Fin.succAbove_ne j t)), hmem _⟩)
        (e.strictMono.comp ((Fin.strictMono_succAbove r).comp (Fin.strictMono_succAbove j)))]
      rw [← hr]
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def]
      push_cast
      ring
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
def opM {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) : Matrix (Fin n) (Fin n) R :=
  fun y z => A y z + (if y = k then c * A i z else 0) + (if z = k then c * A y i else 0)
theorem opM_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) (k i : Fin n) (c : R) :
    IsAlt (opM A k i c) := by
  refine ⟨fun y => ?_, fun y z => ?_⟩
  · unfold opM; split_ifs <;> simp [hA.1, hA.2 i y]
  · unfold opM; rw [hA.2 y z, hA.2 i z, hA.2 i y]; split_ifs <;> ring
theorem opM_apply_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) {y z : Fin n}
    (hy : y ≠ k) (hz : z ≠ k) : opM A k i c y z = A y z := by
  simp [opM, hy, hz]
theorem opM_apply_row {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) {z : Fin n}
    (hz : z ≠ k) : opM A k i c k z = A k z + c * A i z := by
  simp [opM, hz]
theorem det_opM {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {k i : Fin n} (hki : k ≠ i)
    (c : R) : (opM A k i c).det = A.det := by
  set B := Matrix.updateRow A k (A k + c • A i) with hB
  have : opM A k i c = Matrix.updateCol B k (fun y => B y k + c • B y i) := by
    ext y z
    simp only [opM, hB, Matrix.updateCol_apply, Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hy : y = k <;> by_cases hz : z = k
    · subst hy; subst hz; simp [hA.1]
    · subst hy; simp [hz]
    · subst hz; simp [hy]
    · simp [hy, hz]
  rw [this, Matrix.det_updateCol_add_smul_self B hki, hB, Matrix.det_updateRow_add_smul_self A hki]
theorem pfaff_dup {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) {k i : Fin n} (hki : k ≠ i)
    (h2 : ∀ a : R, a + a = 0 → a = 0) :
    pfaff n (A.submatrix (Function.update id k i) (Function.update id k i)) = 0 := by
  set f := Function.update (id : Fin n → Fin n) k i
  have hf : f ∘ (swap i k) = f := by
    funext y
    simp only [Function.comp_apply, f]
    by_cases hy1 : y = i
    · subst hy1; simp [swap_apply_left, Ne.symm hki]
    by_cases hy2 : y = k
    · subst hy2; simp [swap_apply_right, Function.update_apply]
    · rw [swap_apply_of_ne_of_ne hy1 hy2]
  have := pfaff_perm n (swap i k) (A.submatrix f f) (isAlt_submatrix hA f)
  rw [Matrix.submatrix_submatrix, hf, Perm.sign_swap (Ne.symm hki)] at this
  apply h2
  have h4 : (((-1 : ℤˣ) : ℤ) : R) = -1 := by simp
  rw [h4] at this
  linear_combination this
theorem pfaff_opM (m : ℕ) {A : Matrix (Fin (m+2)) (Fin (m+2)) R} (hA : IsAlt A) {k i : Fin (m+2)}
    (hki : k ≠ i) (c : R) (h2 : ∀ a : R, a + a = 0 → a = 0) :
    pfaff (m+2) (opM A k i c) = pfaff (m+2) A := by
  have hd := pfaff_dup A hA hki h2
  set f := Function.update (id : Fin (m+2) → Fin (m+2)) k i with hf
  have hfk : f k = i := by simp [hf]
  have hfn : ∀ y, y ≠ k → f y = y := fun y hy => by simp [hf, hy]
  rw [pfaff_row m _ (opM_isAlt hA k i c) k, pfaff_row m _ hA k]
  rw [pfaff_row m _ (isAlt_submatrix hA f) k] at hd
  have hmin : ∀ (B : Matrix (Fin (m+2)) (Fin (m+2)) R) (j : Fin (m+1)),
      (∀ y z, y ≠ k → z ≠ k → B y z = A y z) →
      B.submatrix (fun t => k.succAbove (j.succAbove t)) (fun t => k.succAbove (j.succAbove t)) =
        A.submatrix (fun t => k.succAbove (j.succAbove t)) (fun t => k.succAbove (j.succAbove t)) := by
    intro B j hB; ext t u
    exact hB _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hmin1 := fun j => hmin (opM A k i c) j (fun y z hy hz => opM_apply_of_ne A k i c hy hz)
  have hmin2 := fun j => hmin (A.submatrix f f) j (fun y z hy hz => by
    simp [Matrix.submatrix_apply, hfn y hy, hfn z hz])
  simp only [hmin1] 
  simp only [hmin2, Matrix.submatrix_apply, hfk, hfn _ (Fin.succAbove_ne k _)] at hd
  have hrow : ∀ j : Fin (m+1), opM A k i c k (k.succAbove j) =
      A k (k.succAbove j) + c * A i (k.succAbove j) := by
    intro j; simp [opM, Fin.succAbove_ne k j]
  simp only [hrow]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← mul_zero c, ← hd, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  ring
end
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {K : Type*} [Field K]
theorem sa1_succ {n : ℕ} (j : Fin n) : (1 : Fin (n+2)).succAbove j.succ = j.succ.succ := by
  rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.succAbove_zero]
theorem sa1_zero {n : ℕ} : (1 : Fin (n+2)).succAbove 0 = 0 := by
  rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_zero]
theorem block_case (n : ℕ) (IH : ∀ S : Matrix (Fin n) (Fin n) K, IsAlt S → S.det = pfaff n S ^ 2)
    (B : Matrix (Fin (n+2)) (Fin (n+2)) K) (hB : IsAlt B)
    (hcl : ∀ k : Fin n, B 0 k.succ.succ = 0 ∧ B 1 k.succ.succ = 0) :
    B.det = pfaff (n+2) B ^ 2 := by
  set S := B.submatrix (fun t : Fin n => t.succ.succ) (fun t : Fin n => t.succ.succ) with hS
  have hpf : pfaff (n+2) B = B 0 1 * pfaff n S := by
    rw [pfaff_succ_succ, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by rw [(hcl j).1]; ring), add_zero]
    simp [hS, Fin.succ_zero_eq_one]
  have hM : (B.submatrix Fin.succ (Fin.succAbove (1 : Fin (n+2)))).det = - B 0 1 * S.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by
      simp only [Matrix.submatrix_apply, sa1_succ, Fin.succ_zero_eq_one, (hcl j).2]; ring), add_zero]
    simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, sa1_zero, sa1_succ, hB.2 0 1, hS]
    simp
  have hdet : B.det = B 0 1 ^ 2 * S.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by rw [(hcl j).1]; ring), add_zero, hB.1 0]
    rw [Fin.succ_zero_eq_one, hM]
    simp
    ring
  rw [hdet, hpf, IH S (isAlt_submatrix hB _)]; ring
theorem det_eq_sq_field (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), IsAlt A → A.det = pfaff n A ^ 2
  | 0, A, _ => by simp [pfaff_zero]
  | 1, A, hA => by rw [Matrix.det_unique, pfaff_one]; simp [hA.1]
  | n+2, A, hA => by
    have IH := det_eq_sq_field h2 n
    have h2' : ∀ a : K, a + a = 0 → a = 0 := fun a ha => by
      have : (2:K) * a = 0 := by rw [two_mul]; exact ha
      exact (mul_eq_zero.1 this).resolve_left h2
    have P : ∀ t : ℕ, ∀ B : Matrix (Fin (n+2)) (Fin (n+2)) K, IsAlt B → B 0 1 ≠ 0 →
        (∀ k : Fin n, t ≤ k.val → B 0 k.succ.succ = 0 ∧ B 1 k.succ.succ = 0) →
        B.det = pfaff (n+2) B ^ 2 := by
      intro t
      induction t with
      | zero => intro B hB _ hcl; exact block_case n IH B hB (fun k => hcl k (Nat.zero_le _))
      | succ t iht =>
        intro B hB ha hcl
        by_cases ht : t < n
        · set k0 : Fin (n+2) := (⟨t, ht⟩ : Fin n).succ.succ with hk0
          have hk00 : k0 ≠ 0 := Fin.succ_ne_zero _
          have hk01 : k0 ≠ 1 := by
            rw [hk0, ← Fin.succ_zero_eq_one]; exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
          obtain ⟨c, hc⟩ : ∃ c, c = -(B k0 1) / B 0 1 := ⟨_, rfl⟩
          obtain ⟨B1, hB1d⟩ : ∃ B1, B1 = opM B k0 0 c := ⟨_, rfl⟩
          have hB1 : IsAlt B1 := hB1d ▸ opM_isAlt hB k0 0 c
          obtain ⟨d, hd⟩ : ∃ d, d = -(B1 k0 0) / B1 1 0 := ⟨_, rfl⟩
          obtain ⟨B2, hB2d⟩ : ∃ B2, B2 = opM B1 k0 1 d := ⟨_, rfl⟩
          have hB2 : IsAlt B2 := hB2d ▸ opM_isAlt hB1 k0 1 d
          have e10 : B1 1 0 = - B 0 1 := by
            rw [hB1d, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) (Ne.symm hk00), hB.2 0 1]
          have e01 : B2 0 1 = B 0 1 := by
            rw [hB2d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) (Ne.symm hk01), hB1d,
              opM_apply_of_ne _ _ _ _ (Ne.symm hk00) (Ne.symm hk01)]
          have hdet : B2.det = B.det := by rw [hB2d, det_opM hB1 hk01, hB1d, det_opM hB hk00]
          have hpf : pfaff (n+2) B2 = pfaff (n+2) B := by
            rw [hB2d, pfaff_opM n hB1 hk01 d h2', hB1d, pfaff_opM n hB hk00 c h2']
          rw [← hdet, ← hpf]
          refine iht B2 hB2 (by rw [e01]; exact ha) (fun k hk => ?_)
          by_cases hkt : k.val = t
          · have hk : k.succ.succ = k0 := by rw [hk0]; congr 2; exact Fin.ext hkt
            rw [hk]
            have e1 : B2 k0 1 = 0 := by
              rw [hB2d, opM_apply_row _ _ _ _ (Ne.symm hk01), hB1.1 1, hB1d,
                opM_apply_row _ _ _ _ (Ne.symm hk01), hc]
              field_simp
              ring
            have e0 : B2 k0 0 = 0 := by
              rw [hB2d, opM_apply_row _ _ _ _ (Ne.symm hk00), hd]
              have hne : B1 1 0 ≠ 0 := by rw [e10]; exact neg_ne_zero.2 ha
              field_simp
              ring
            exact ⟨by rw [hB2.2 k0 0, e0, neg_zero], by rw [hB2.2 k0 1, e1, neg_zero]⟩
          · have hk' : t + 1 ≤ k.val := by omega
            have hne : k.succ.succ ≠ k0 := fun e => hkt (by
              have := congrArg Fin.val e; simp [hk0] at this; exact this)
            rw [hB2d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) hne, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) hne,
              hB1d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) hne, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) hne]
            exact hcl k hk'
        · exact iht B hB ha (fun k hk => hcl k (by have := k.isLt; omega))
    by_cases hrow : ∀ j, A 0 j = 0
    · rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow, pfaff_succ_succ,
        Finset.sum_eq_zero (fun j _ => by rw [hrow]; ring)]
      ring
    · push Not at hrow
      obtain ⟨j, hj⟩ := hrow
      have hj0 : j ≠ 0 := by rintro rfl; exact hj (hA.1 0)
      set σ : Perm (Fin (n+2)) := swap 1 j
      have hσ0 : σ 0 = 0 := swap_apply_of_ne_of_ne (by simp) (Ne.symm hj0)
      have hσ1 : σ 1 = j := swap_apply_left _ _
      have hB := isAlt_submatrix hA σ
      have key := P n (A.submatrix σ σ) hB (by simp [hσ0, hσ1, hj])
        (fun k hk => absurd k.isLt (by omega))
      rw [Matrix.det_submatrix_equiv_self, pfaff_perm _ σ A hA, mul_pow] at key
      rw [key]
      have : ((((Perm.sign σ : ℤˣ) : ℤ) : K)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [this, one_mul]
end
end CatalyticMatching.Impl
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
section
variable {R : Type} [CommRing R]
def FF (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (σ : Perm (Fin n)) : R :=
  ((Perm.sign σ : ℤ) : R) * ∏ j : Fin (n/2), A (σ ⟨2*j.val, by omega⟩) (σ ⟨2*j.val+1, by omega⟩)
def SS (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : R := ∑ σ : Perm (Fin n), FF n A σ
theorem pfaffian_eq [Algebra ℚ R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : Even n) :
    pfaffian A = algebraMap ℚ R ((2^(n/2) * (n/2).factorial : ℚ)⁻¹) * SS n A := by
  unfold pfaffian SS FF
  rw [dif_pos h]
theorem pfaffian_odd [Algebra ℚ R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : ¬ Even n) :
    pfaffian A = 0 := by
  unfold pfaffian; rw [dif_neg h]
def blk (m : ℕ) (i : Fin ((m+2)/2)) : Perm (Fin (m+2)) :=
  swap ⟨0, by omega⟩ ⟨2*i.val, by omega⟩ * swap ⟨1, by omega⟩ ⟨2*i.val+1, by omega⟩
theorem blk_even (m : ℕ) (i j : Fin ((m+2)/2)) :
    blk m i ⟨2*j.val, by omega⟩ = ⟨2*(swap ⟨0, by omega⟩ i j).val, by omega⟩ := by
  have hs : (swap (⟨0, by omega⟩ : Fin ((m+2)/2)) i j).val =
      if j.val = 0 then i.val else if j.val = i.val then 0 else j.val := by
    rw [swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
  apply Fin.ext
  simp only [hs]
  simp only [blk, Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
theorem blk_odd (m : ℕ) (i j : Fin ((m+2)/2)) :
    blk m i ⟨2*j.val+1, by omega⟩ = ⟨2*(swap ⟨0, by omega⟩ i j).val+1, by omega⟩ := by
  have hs : (swap (⟨0, by omega⟩ : Fin ((m+2)/2)) i j).val =
      if j.val = 0 then i.val else if j.val = i.val then 0 else j.val := by
    rw [swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
  apply Fin.ext
  simp only [hs]
  simp only [blk, Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
theorem sign_blk (m : ℕ) (i : Fin ((m+2)/2)) : Perm.sign (blk m i) = 1 := by
  unfold blk
  rw [Perm.sign_mul]
  by_cases hi : i.val = 0
  · have h1 : (⟨0, by omega⟩ : Fin (m+2)) = ⟨2*i.val, by omega⟩ := by ext; simp [hi]
    have h2 : (⟨1, by omega⟩ : Fin (m+2)) = ⟨2*i.val+1, by omega⟩ := by ext; simp [hi]
    rw [← h1, ← h2, swap_self, swap_self]; simp
  · rw [Perm.sign_swap, Perm.sign_swap]
    · simp
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
theorem FF_blk (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (σ : Perm (Fin (m+2)))
    (i : Fin ((m+2)/2)) : FF (m+2) A (σ * blk m i) = FF (m+2) A σ := by
  unfold FF
  rw [Perm.sign_mul, sign_blk, mul_one]
  congr 1
  simp only [Perm.mul_apply, blk_even, blk_odd]
  exact Equiv.prod_comp (swap ⟨0, by omega⟩ i)
    (fun j : Fin ((m+2)/2) => A (σ ⟨2*j.val, by omega⟩) (σ ⟨2*j.val+1, by omega⟩))
theorem FF_swap01 (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (hA : IsAlt A)
    (σ : Perm (Fin (m+2))) : FF (m+2) A (σ * swap 0 1) = FF (m+2) A σ := by
  unfold FF
  rw [Perm.sign_mul, Perm.sign_swap (by simp [Fin.ext_iff])]
  have j0 : 0 < (m+2)/2 := by omega
  rw [Fintype.prod_eq_mul_prod_compl (⟨0, j0⟩ : Fin ((m+2)/2)),
    Fintype.prod_eq_mul_prod_compl (⟨0, j0⟩ : Fin ((m+2)/2))]
  have hrest : ∏ j ∈ ({(⟨0, j0⟩ : Fin ((m+2)/2))}ᶜ : Finset _),
      A ((σ * swap 0 1 : Perm (Fin (m+2))) ⟨2*j.val, by omega⟩) ((σ * swap 0 1 : Perm (Fin (m+2))) ⟨2*j.val+1, by omega⟩) =
      ∏ j ∈ ({(⟨0, j0⟩ : Fin ((m+2)/2))}ᶜ : Finset _),
      A (σ ⟨2*j.val, by omega⟩) (σ ⟨2*j.val+1, by omega⟩) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j.val ≠ 0 := by
      intro h; apply (Finset.mem_compl.1 hj); simp [Fin.ext_iff, h]
    simp only [Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
  rw [hrest]
  have h0 : (σ * swap 0 1 : Perm (Fin (m+2))) ⟨2*(⟨0, j0⟩ : Fin ((m+2)/2)).val, by omega⟩ = σ 1 := by
    simp only [Perm.mul_apply]; congr 1
  have h1 : (σ * swap 0 1 : Perm (Fin (m+2))) ⟨2*(⟨0, j0⟩ : Fin ((m+2)/2)).val+1, by omega⟩ = σ 0 := by
    simp only [Perm.mul_apply]; congr 1
  have h0' : (⟨2*(⟨0, j0⟩ : Fin ((m+2)/2)).val, by omega⟩ : Fin (m+2)) = 0 := by ext; simp
  have h1' : (⟨2*(⟨0, j0⟩ : Fin ((m+2)/2)).val+1, by omega⟩ : Fin (m+2)) = 1 := by ext; simp
  rw [h0, h1, h0', h1', hA.2 (σ 0) (σ 1)]
  push_cast
  ring
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
section
variable {R : Type} [CommRing R]
def tau (m : ℕ) (hm : m % 2 = 0) (p : Fin (m+2)) : Perm (Fin (m+2)) :=
  if p.val % 2 = 0 then blk m ⟨p.val/2, by have := p.isLt; omega⟩ else blk m ⟨p.val/2, by have := p.isLt; omega⟩ * swap 0 1
theorem tau_zero (m : ℕ) (hm : m % 2 = 0) (p : Fin (m+2)) : tau m hm p 0 = p := by
  unfold tau
  split_ifs with h
  · have := blk_even m ⟨p.val/2, by have := p.isLt; omega⟩ ⟨0, by omega⟩
    have e0 : (⟨2*(⟨0, by omega⟩ : Fin ((m+2)/2)).val, by omega⟩ : Fin (m+2)) = 0 := by ext; simp
    rw [e0] at this
    rw [this]; apply Fin.ext; simp only [swap_apply_left]; omega
  · have := blk_odd m ⟨p.val/2, by have := p.isLt; omega⟩ ⟨0, by omega⟩
    have e1 : (⟨2*(⟨0, by omega⟩ : Fin ((m+2)/2)).val+1, by omega⟩ : Fin (m+2)) = 1 := by ext; simp
    rw [e1] at this
    rw [Perm.mul_apply, swap_apply_left, this]; apply Fin.ext; simp only [swap_apply_left]; omega
theorem FF_tau (m : ℕ) (hm : m % 2 = 0) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (hA : IsAlt A)
    (σ : Perm (Fin (m+2))) (p : Fin (m+2)) : FF (m+2) A (σ * tau m hm p) = FF (m+2) A σ := by
  unfold tau
  split_ifs
  · exact FF_blk m A σ _
  · rw [← mul_assoc, FF_swap01 m A hA, FF_blk]
theorem SS_fix0 (m : ℕ) (hm : m % 2 = 0) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (hA : IsAlt A) :
    SS (m+2) A = ((m+2 : ℕ) : R) * ∑ σ ∈ univ.filter (fun σ : Perm (Fin (m+2)) => σ 0 = 0), FF (m+2) A σ := by
  unfold SS
  rw [← Finset.sum_fiberwise (s := univ) (g := fun σ : Perm (Fin (m+2)) => σ.symm 0)]
  have hfib : ∀ p : Fin (m+2), ∑ σ ∈ univ.filter (fun σ : Perm (Fin (m+2)) => σ.symm 0 = p), FF (m+2) A σ =
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin (m+2)) => σ 0 = 0), FF (m+2) A σ := by
    intro p
    refine Finset.sum_nbij' (fun σ => σ * tau m hm p) (fun σ => σ * (tau m hm p)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Perm.mul_apply, tau_zero, ← hσ]; exact Equiv.apply_symm_apply σ 0
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.symm_apply_eq, Perm.mul_apply,
        show (tau m hm p)⁻¹ p = 0 from Perm.inv_eq_iff_eq.2 (tau_zero m hm p).symm, hσ]
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; exact (FF_tau m hm A hA σ p).symm
  rw [Finset.sum_congr rfl (fun p _ => hfib p), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
theorem prod_split (m : ℕ) (g : ℕ → R) :
    ∏ j : Fin ((m+2)/2), g j.val = g 0 * ∏ j : Fin (m/2), g (j.val + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => g j), Fin.prod_univ_eq_prod_range (fun j => g (j+1)),
    show (m+2)/2 = m/2 + 1 by omega, Finset.prod_range_succ']
  ring
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
section
variable {R : Type} [CommRing R]
def ep (m : ℕ) (q : Fin (m+1)) (t : Fin m) : Fin (m+2) := (swap (0 : Fin (m+1)) q t.succ).succ
theorem prod_pairs_split (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (τ : Perm (Fin (m+2))) :
    ∏ j : Fin ((m+2)/2), A (τ ⟨2*j.val, by omega⟩) (τ ⟨2*j.val+1, by omega⟩) =
      A (τ 0) (τ 1) * ∏ j : Fin (m/2),
        A (τ (Fin.succ (Fin.succ ⟨2*j.val, by omega⟩))) (τ (Fin.succ (Fin.succ ⟨2*j.val+1, by omega⟩))) := by
  let g : ℕ → R := fun j => if h : 2*j+1 < m+2 then A (τ ⟨2*j, by omega⟩) (τ ⟨2*j+1, h⟩) else 1
  have h1 : ∏ j : Fin ((m+2)/2), A (τ ⟨2*j.val, by omega⟩) (τ ⟨2*j.val+1, by omega⟩) =
      ∏ j : Fin ((m+2)/2), g j.val := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [g]; rw [dif_pos (by omega)]
  rw [h1, prod_split]
  have hg0 : g 0 = A (τ 0) (τ 1) := by
    dsimp only [g]; split_ifs with h
    · rfl
    · exfalso; omega
  rw [hg0]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  dsimp only [g]; split_ifs with h
  · congr 2 <;> ext <;> simp <;> ring
  · exfalso; omega
theorem FF_dd (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (q : Fin (m+1)) (σ₂ : Perm (Fin m)) :
    FF (m+2) A (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, σ₂))) =
      (if q = 0 then 1 else -1 : R) * A 0 q.succ * FF m (A.submatrix (ep m q) (ep m q)) σ₂ := by
  unfold FF
  rw [prod_pairs_split]
  have e0 : (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, σ₂)) : Perm (Fin (m+2))) 0 = 0 := by
    simp
  have e1 : (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, σ₂)) : Perm (Fin (m+2))) 1 = q.succ := by
    simp
  have e2 : ∀ t : Fin m, (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, σ₂)) : Perm (Fin (m+2)))
      t.succ.succ = ep m q (σ₂ t) := by
    intro t; simp [ep]
  rw [e0, e1]
  simp only [e2, Matrix.submatrix_apply]
  rw [Perm.decomposeFin.symm_sign, Perm.decomposeFin.symm_sign]
  by_cases hq : q = 0
  · simp [hq]; ring
  · simp [hq]; ring
theorem fix0_sum (m : ℕ) (A : Matrix (Fin (m+2)) (Fin (m+2)) R) :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin (m+2)) => σ 0 = 0), FF (m+2) A σ =
      ∑ q : Fin (m+1), (if q = 0 then 1 else -1 : R) * A 0 q.succ * SS m (A.submatrix (ep m q) (ep m q)) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Perm.decomposeFin_symm_apply_zero]
  rw [Fintype.sum_eq_single 0 (fun p hp => by simp [hp])]
  simp only [if_true]
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [SS, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ₂ _ => FF_dd m A q σ₂)
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
section
variable {R : Type} [CommRing R]
def piq (m : ℕ) (q : Fin (m+1)) : Perm (Fin m) := if h : q = 0 then 1 else Fin.cycleRange (q.pred h)
theorem ep_eq (m : ℕ) (q : Fin (m+1)) (t : Fin m) : ep m q t = (q.succAbove (piq m q t)).succ := by
  unfold ep piq
  congr 1
  by_cases hq : q = 0
  · subst hq; simp
  · rw [dif_neg hq]
    have hpos : 0 < q.val := Fin.pos_iff_ne_zero.2 hq
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := q.isLt; omega⟩
    set q' := q.pred hq with hq'
    have hqv : q.val = q'.val + 1 := by simp [hq']; omega
    rcases lt_trichotomy t q' with h | h | h
    · rw [Fin.cycleRange_of_lt h]
      have hv : (t + 1 : Fin (m'+1)).val = t.val + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le h (Fin.le_last _))
      have hlt : t.val < q'.val := h
      have hne0 : t.succ ≠ 0 := Fin.succ_ne_zero t
      have hneq : t.succ ≠ q := fun e => by have := congrArg Fin.val e; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne0 hneq]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [hv]; omega)]
      ext; simp [hv]
    · subst h
      rw [Fin.cycleRange_self]
      rw [show q'.succ = q by simp [hq'], swap_apply_right]
      have h0 : ((0 : Fin (m'+1)) : ℕ) = 0 := rfl
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.coe_castSucc, h0]; omega)]
      rfl
    · rw [Fin.cycleRange_of_gt h]
      have hlt : q'.val < t.val := h
      have hne0 : t.succ ≠ 0 := Fin.succ_ne_zero t
      have hneq : t.succ ≠ q := fun e => by have := congrArg Fin.val e; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne0 hneq]
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
theorem sign_piq (m : ℕ) (q : Fin (m+1)) :
    (if q = 0 then 1 else -1 : R) * ((Perm.sign (piq m q) : ℤ) : R) = (-1 : R) ^ (q : ℕ) := by
  unfold piq
  by_cases hq : q = 0
  · subst hq; simp
  · rw [dif_neg hq, if_neg hq, Fin.sign_cycleRange]
    have hqv : q.val = (q.pred hq).val + 1 := by simp; have := Fin.pos_iff_ne_zero.2 hq; omega
    rw [hqv, pow_succ]; push_cast; ring
theorem cnat (m : ℕ) (h : m % 2 = 0) :
    (m+2) * (2^(m/2) * (m/2).factorial) = 2^((m+2)/2) * ((m+2)/2).factorial := by
  rw [show (m+2)/2 = m/2 + 1 by omega, Nat.factorial_succ, pow_succ]
  have : m + 2 = 2 * (m/2 + 1) := by omega
  rw [this]; ring
theorem SS_eq : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), IsAlt A → n % 2 = 0 →
    SS n A = ((2^(n/2) * (n/2).factorial : ℕ) : R) * pfaff n A
  | 0, A, _, _ => by simp [SS, FF, pfaff_zero]
  | 1, _, _, h => absurd h (by norm_num)
  | m+2, A, hA, h => by
    rw [SS_fix0 m (by omega) A hA, fix0_sum, pfaff_succ_succ]
    have key : ∀ q : Fin (m+1), SS m (A.submatrix (ep m q) (ep m q)) =
        ((2^(m/2) * (m/2).factorial : ℕ) : R) * ((Perm.sign (piq m q) : ℤ) : R) *
          pfaff m (A.submatrix (fun k => (q.succAbove k).succ) (fun k => (q.succAbove k).succ)) := by
      intro q
      rw [SS_eq m _ (isAlt_submatrix hA _) (by omega)]
      have e : A.submatrix (ep m q) (ep m q) =
          (A.submatrix (fun k => (q.succAbove k).succ) (fun k => (q.succAbove k).succ)).submatrix
            (piq m q) (piq m q) := by
        ext i j; simp [ep_eq]
      rw [e, pfaff_perm m _ _ (isAlt_submatrix hA _)]; ring
    simp only [key]
    rw [← cnat m (by omega), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← sign_piq m q]
    push_cast
    ring
theorem pfaffian_eq_pfaff [Algebra ℚ R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) :
    pfaffian A = pfaff n A := by
  by_cases h : Even n
  · rw [pfaffian_eq A h, SS_eq n A hA (Nat.even_iff.1 h), ← mul_assoc]
    have : (algebraMap ℚ R) ((2 ^ (n / 2) * ((n / 2).factorial : ℚ))⁻¹) *
        (((2 ^ (n / 2) * (n / 2).factorial : ℕ)) : R) = 1 := by
      rw [show (((2 ^ (n / 2) * (n / 2).factorial : ℕ)) : R) =
        algebraMap ℚ R ((2 ^ (n / 2) * (n / 2).factorial : ℕ) : ℚ) from (map_natCast _ _).symm, ← map_mul]
      rw [show ((2 ^ (n / 2) * (n / 2).factorial : ℕ) : ℚ) = 2 ^ (n / 2) * ((n / 2).factorial : ℚ) by
        push_cast; ring]
      rw [inv_mul_cancel₀ (by positivity), map_one]
    rw [this, one_mul]
  · rw [pfaffian_odd A h, pfaff_odd n A (by have := Nat.not_even_iff_odd.1 h; exact Nat.odd_iff.1 this)]
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
open Classical
section
variable {n : ℕ} (G : SimpleGraph (Fin n))
def pr (σ : Perm (Fin n)) (j : Fin (n/2)) : Sym2 (Fin n) :=
  s(σ ⟨2*j.val, by omega⟩, σ ⟨2*j.val+1, by omega⟩)
def AllAdj (σ : Perm (Fin n)) : Prop := ∀ j : Fin (n/2), G.Adj (σ ⟨2*j.val, by omega⟩) (σ ⟨2*j.val+1, by omega⟩)
def orient (σ : Perm (Fin n)) : ℤ :=
  ∏ j : Fin (n/2), if σ ⟨2*j.val, by omega⟩ < σ ⟨2*j.val+1, by omega⟩ then 1 else -1
noncomputable def mOf (σ : Perm (Fin n)) : Finset G.edgeSet :=
  univ.filter (fun e : G.edgeSet => ∃ j, (e : Sym2 (Fin n)) = pr σ j)
theorem pr_inj (σ : Perm (Fin n)) {j j' : Fin (n/2)} (h : pr σ j = pr σ j') : j = j' := by
  unfold pr at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val (σ.injective h1); simp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val (σ.injective h1); simp at this; omega
theorem mOf_eq_image (σ : Perm (Fin n)) (h : AllAdj G σ) :
    mOf G σ = univ.image (fun j => (⟨pr σ j, G.mem_edgeSet.2 (h j)⟩ : G.edgeSet)) := by
  ext e; simp only [mOf, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj.symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
theorem mOf_pm (σ : Perm (Fin n)) (hn : Even n) (h : AllAdj G σ) :
    MulmuleyVV.Matching.IsPerfectMatchingEdges G (mOf G σ) := by
  intro v
  set a := σ.symm v with ha
  have hav : σ a = v := by simp [ha]
  have hn2 : a.val / 2 < n / 2 := by
    obtain ⟨k, hk⟩ := hn; have := a.isLt; omega
  set j0 : Fin (n/2) := ⟨a.val/2, hn2⟩
  have hv0 : v ∈ pr σ j0 := by
    unfold pr
    rcases Nat.even_or_odd a.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Sym2.mem_iff]; left; rw [← hav]; congr 1; ext; simp [j0]; omega
    · rw [Sym2.mem_iff]; right; rw [← hav]; congr 1; ext; simp [j0]; omega
  refine ⟨⟨pr σ j0, G.mem_edgeSet.2 (h j0)⟩, ⟨?_, hv0⟩, ?_⟩
  · simp only [mOf, mem_filter, mem_univ, true_and]; exact ⟨j0, rfl⟩
  · rintro e ⟨he, hve⟩
    simp only [mOf, mem_filter, mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he
    apply Subtype.ext
    rw [hj]; congr 1
    rw [hj] at hve; unfold pr at hve
    rw [Sym2.mem_iff] at hve
    apply Fin.ext
    rcases hve with h1 | h1
    · have : a = ⟨2*j.val, by omega⟩ := by rw [ha, h1]; simp
      have := congrArg Fin.val this; simp [j0] at this ⊢; omega
    · have : a = ⟨2*j.val+1, by omega⟩ := by rw [ha, h1]; simp
      have := congrArg Fin.val this; simp [j0] at this ⊢; omega
variable {R : Type} [CommRing R]
theorem prod_tutte (σ : Perm (Fin n)) (f : G.edgeSet → R) :
    ∏ j : Fin (n/2), tutteEval G f (σ ⟨2*j.val, by omega⟩) (σ ⟨2*j.val+1, by omega⟩) =
      if AllAdj G σ then (orient σ : R) * ∏ e ∈ mOf G σ, f e else 0 := by
  split_ifs with h
  · rw [mOf_eq_image G σ h, Finset.prod_image (fun j _ k _ hjk => pr_inj σ (congrArg Subtype.val hjk))]
    unfold orient
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [tutteEval, dif_pos (h j)]
    split_ifs <;> simp [pr]
  · unfold AllAdj at h; push_neg at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [tutteEval, dif_neg hj]
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset
open Classical
section
variable {n : ℕ} (G : SimpleGraph (Fin n))
noncomputable def cnt (M : Finset G.edgeSet) : ℤ :=
  ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => AllAdj G σ ∧ mOf G σ = M), (Perm.sign σ : ℤ) * orient σ
noncomputable def eps (M : Finset G.edgeSet) : ℚ :=
  if Even n then ((2^(n/2) * (n/2).factorial : ℚ))⁻¹ * cnt G M else 0
noncomputable def PMs : Finset (Finset G.edgeSet) :=
  univ.filter (fun M => MulmuleyVV.Matching.IsPerfectMatchingEdges G M)
variable {R : Type} [CommRing R] [Algebra ℚ R]
theorem master (f : G.edgeSet → R) :
    pfaffian (tutteEval G f) = ∑ M ∈ PMs G, algebraMap ℚ R (eps G M) * ∏ e ∈ M, f e := by
  by_cases hn : Even n
  · rw [pfaffian_eq _ hn]
    have hSS : SS n (tutteEval G f) = ∑ M ∈ PMs G, ((cnt G M : ℤ) : R) * ∏ e ∈ M, f e := by
      unfold SS FF
      simp only [prod_tutte]
      have h1 : ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : R) *
          (if AllAdj G σ then (orient σ : R) * ∏ e ∈ mOf G σ, f e else 0) =
          ∑ σ ∈ univ.filter (AllAdj G), (((Perm.sign σ : ℤ) * orient σ : ℤ) : R) * ∏ e ∈ mOf G σ, f e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        split_ifs <;> push_cast <;> ring
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := mOf G) (t := PMs G)]
      · refine Finset.sum_congr rfl (fun M _ => ?_)
        rw [cnt, Finset.filter_filter, Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        simp only [mem_filter] at hσ
        rw [hσ.2.2]
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        simp only [PMs, mem_filter, mem_univ, true_and]
        exact mOf_pm G σ hn hσ
    rw [hSS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun M _ => ?_)
    rw [eps, if_pos hn, map_mul, map_intCast]; ring
  · rw [pfaffian_odd _ hn]
    symm; apply Finset.sum_eq_zero; intro M _
    rw [eps, if_neg hn, map_zero, zero_mul]
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset Polynomial
open Classical
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ) (W : G.edgeSet → ℕ)
noncomputable def T (M : Finset G.edgeSet) : ℚ[X] :=
  C (eps G M) * ∏ f ∈ M, monomial (W f) (a f)
theorem Pf_eq : pfaffian (weightedMatrix G a W) = ∑ M ∈ PMs G, T G a W M := by
  unfold weightedMatrix
  rw [master]
  refine Finset.sum_congr rfl (fun M _ => ?_)
  rw [T, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
noncomputable def P0' (e : G.edgeSet) : ℚ[X] := ∑ M ∈ (PMs G).filter (fun M => e ∉ M), T G a W M
noncomputable def P1' (e : G.edgeSet) : ℚ[X] :=
  ∑ M ∈ (PMs G).filter (fun M => e ∈ M), C (eps G M * a e) * ∏ f ∈ M.erase e, monomial (W f) (a f)
theorem pfAe (e : G.edgeSet) :
    pfaffian (edgeMatrix G a W e) = C (P0' G a W e) + X * C (P1' G a W e) := by
  unfold edgeMatrix
  rw [master, ← Finset.sum_filter_add_sum_filter_not (PMs G) (fun M => e ∈ M), add_comm]
  congr 1
  · rw [P0', map_sum]
    refine Finset.sum_congr rfl (fun M hM => ?_)
    simp only [mem_filter] at hM
    rw [T, map_mul, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, map_prod]
    congr 1
    refine Finset.prod_congr rfl (fun f hf => ?_)
    rw [if_neg (show f ≠ e from fun h => hM.2 (h ▸ hf))]
  · rw [P1', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun M hM => ?_)
    simp only [mem_filter] at hM
    rw [← Finset.mul_prod_erase M _ hM.2, if_pos rfl]
    have : ∏ f ∈ M.erase e, (if f = e then C (C (a f)) * X else C (monomial (W f) (a f))) =
        C (∏ f ∈ M.erase e, monomial (W f) (a f)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl (fun f hf => ?_)
      rw [if_neg (Finset.ne_of_mem_erase hf)]
    rw [this, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, map_mul, map_mul, map_mul]
    ring
theorem P0_eq (e : G.edgeSet) : P0 G a W e = P0' G a W e := by
  rw [P0, pfAe]; simp
theorem P1_eq (e : G.edgeSet) : P1 G a W e = P1' G a W e := by
  rw [P1, pfAe]; simp
theorem XP1 (e : G.edgeSet) :
    X ^ (W e) * P1' G a W e = ∑ M ∈ (PMs G).filter (fun M => e ∈ M), T G a W M := by
  rw [P1', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun M hM => ?_)
  simp only [mem_filter] at hM
  rw [T, ← Finset.mul_prod_erase M _ hM.2, ← C_mul_X_pow_eq_monomial, map_mul]
  ring
theorem Pf_split (e : G.edgeSet) :
    pfaffian (weightedMatrix G a W) = P0' G a W e + X ^ (W e) * P1' G a W e := by
  rw [XP1, Pf_eq, P0', add_comm, Finset.sum_filter_add_sum_filter_not]
theorem coeff_T (M : Finset G.edgeSet) (w : ℕ) :
    (T G a W M).coeff w = if (∑ f ∈ M, W f) = w then eps G M * ∏ f ∈ M, a f else 0 := by
  have : ∏ f ∈ M, monomial (W f) (a f) = monomial (∑ f ∈ M, W f) (∏ f ∈ M, a f) := by
    induction M using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [prod_insert hx, prod_insert hx, sum_insert hx, ih, monomial_mul_monomial]
  rw [T, this, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp
theorem eval_T (M : Finset G.edgeSet) : (T G a W M).eval 1 = eps G M * ∏ f ∈ M, a f := by
  rw [T, eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl (fun f _ => ?_)
  simp [eval_monomial]
theorem Pf_eval : (pfaffian (weightedMatrix G a W)).eval 1 = pfaffian (tutteEval G a) := by
  rw [Pf_eq, eval_finsetSum, master]
  refine Finset.sum_congr rfl (fun M _ => ?_)
  rw [eval_T, Algebra.algebraMap_self, RingHom.id_apply]
end
end L310
namespace L310
open CatalyticMatching.Impl CatalyticMatching.General Equiv Finset Polynomial
open Classical
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ) (W : G.edgeSet → ℕ)
theorem pm_eq : MulmuleyVV.Matching.perfectMatchings G = PMs G := by
  ext M; simp [MulmuleyVV.Matching.perfectMatchings, PMs]
theorem single_sum_apply (M : Finset G.edgeSet) (g : G.edgeSet) :
    (∑ f ∈ M, Finsupp.single f 1 : G.edgeSet →₀ ℕ) g = if g ∈ M then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]
theorem mc_eq (M : Finset G.edgeSet) (hM : M ∈ PMs G) :
    matchingCoefficient G a M = eps G M * ∏ f ∈ M, a f := by
  unfold matchingCoefficient
  rw [master, MvPolynomial.coeff_sum]
  have hterm : ∀ M' : Finset G.edgeSet,
      MvPolynomial.coeff (∑ e ∈ M, Finsupp.single e 1)
        (algebraMap ℚ (MvPolynomial G.edgeSet ℚ) (eps G M') *
          ∏ e ∈ M', (MvPolynomial.C (a e) * MvPolynomial.X e)) =
      if M' = M then eps G M' * ∏ f ∈ M', a f else 0 := by
    intro M'
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hX : ∏ e ∈ M', (MvPolynomial.X e : MvPolynomial G.edgeSet ℚ) =
        MvPolynomial.monomial (∑ e ∈ M', Finsupp.single e 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]; rfl
    rw [hX, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    by_cases h : M' = M
    · subst h; simp
    · rw [if_neg h, if_neg]
      · simp
      · intro hs; apply h
        ext g
        have := congrArg (fun s : G.edgeSet →₀ ℕ => s g) hs
        simp only [single_sum_apply] at this
        by_cases hg : g ∈ M' <;> by_cases hg' : g ∈ M <;> simp_all
  simp only [hterm]
  rw [Finset.sum_ite_eq' (PMs G) M, if_pos hM]
theorem cw_eq (e : G.edgeSet) (w : ℕ) :
    coefficientWithout G a W e w = (P0' G a W e).coeff w := by
  unfold coefficientWithout
  rw [P0', finsetSum_coeff, pm_eq]
  simp only [coeff_T]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun M hM => ?_)
  rw [mc_eq G a M hM]
  by_cases h1 : (∑ f ∈ M, W f) = w <;> by_cases h2 : e ∈ M <;> simp [h1, h2]
theorem row (v : Fin n) :
    ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))), X ^ (W e) * P1' G a W e =
      pfaffian (weightedMatrix G a W) := by
  simp only [XP1]
  rw [Pf_eq]
  refine (Finset.sum_comm' (f := fun (_ : G.edgeSet) (M : Finset G.edgeSet) => T G a W M) (t' := PMs G) (s' := fun M : Finset G.edgeSet => M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))) ?_).trans ?_
  rotate_left
  · refine Finset.sum_congr rfl (fun M hM => ?_)
    rw [Finset.sum_const]
    have hpm : MulmuleyVV.Matching.IsPerfectMatchingEdges G M := by simpa [PMs] using hM
    obtain ⟨e, ⟨he1, he2⟩, hu⟩ := hpm v
    have : M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))) = {e} := by
      ext g; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hu g h, fun h => h ▸ ⟨he1, he2⟩⟩
    rw [this, card_singleton, one_smul]
  · intro e M
    simp only [mem_filter, mem_univ, true_and]
    tauto
theorem det_ne_zero_of_rank (A : Matrix (Fin n) (Fin n) ℚ) (h : A.rank = n) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hk : 0 < Module.finrank ℚ (LinearMap.ker A.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.2
    exact ⟨⟨v, by simpa using hv⟩, by simpa using hv0⟩
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.rank] at h
  simp only [Module.finrank_fin_fun] at this
  omega
theorem tutte_alt : IsAlt (tutteEval G a) := by
  constructor
  · intro i; simp [tutteEval]
  · intro i j
    unfold tutteEval
    by_cases h : G.Adj i j
    · have h' : G.Adj j i := h.symm
      rw [dif_pos h', dif_pos h]
      have hne : i ≠ j := G.ne_of_adj h
      have hs : (⟨s(j, i), G.mem_edgeSet.mpr h'⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.mpr h⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hs]
      rcases lt_or_gt_of_ne hne with hl | hl
      · rw [if_neg (not_lt.2 hl.le), if_pos hl]
      · rw [if_pos hl, if_neg (not_lt.2 hl.le), neg_neg]
    · have h' : ¬ G.Adj j i := fun h2 => h h2.symm
      rw [dif_neg h', dif_neg h, neg_zero]
end
end L310
open CatalyticMatching.General in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∃ M : Finset G.edgeSet, MulmuleyVV.Matching.IsPerfectMatchingEdges G M)
    (a : G.edgeSet → ℚ) (hfull : (tutteEval G a).rank = n) (W : G.edgeSet → ℕ) :
    ∃ w0 : ℕ, leastDegree (pfaffian (weightedMatrix G a W)) = some w0 ∧
      ((∃ (e : G.edgeSet) (we wb : ℕ),
        leastDegree (P0 G a W e) = some wb ∧
        leastDegree (P1 G a W e) = some we ∧ W e + we = wb ∧
        pfaffian (edgeMatrix G a W e) =
          Polynomial.C (P0 G a W e) + Polynomial.X * Polynomial.C (P1 G a W e)) ∨
      (MulmuleyVV.Matching.IsPerfectMatchingEdges G (coefficientMatching G a W w0) ∧
        ∀ e : G.edgeSet, e ∈ coefficientMatching G a W w0 ↔ (P0 G a W e).coeff w0 = 0)) := by
  classical
  open L310 CatalyticMatching.Impl Polynomial Finset in
  have hdet := det_ne_zero_of_rank _ hfull
  have hpf : pfaffian (tutteEval G a) ≠ 0 := by
    rw [L310.pfaffian_eq_pfaff _ (L310.tutte_alt G a)]
    intro h0
    apply hdet
    rw [CatalyticMatching.Impl.det_eq_sq_field (by norm_num) n _ (L310.tutte_alt G a), h0]
    ring
  set Pf := pfaffian (weightedMatrix G a W) with hPfdef
  have hPf : Pf ≠ 0 := by
    intro h0; apply hpf; rw [← L310.Pf_eval G a W, ← hPfdef, h0, Polynomial.eval_zero]
  refine ⟨Pf.natTrailingDegree, by simp [leastDegree, hPf], ?_⟩
  by_cases hth : ∃ e, L310.P0' G a W e ≠ 0 ∧ L310.P1' G a W e ≠ 0 ∧
      W e + (L310.P1' G a W e).natTrailingDegree = (L310.P0' G a W e).natTrailingDegree
  · obtain ⟨e, h0, h1, heq⟩ := hth
    left
    refine ⟨e, _, _, ?_, ?_, heq, ?_⟩
    · simp [leastDegree, L310.P0_eq, h0]
    · simp [leastDegree, L310.P1_eq, h1]
    · rw [L310.pfAe, L310.P0_eq, L310.P1_eq]
  · right
    push_neg at hth
    set w0 := Pf.natTrailingDegree with hw0
    set c := Pf.coeff w0 with hc
    have hc0 : c ≠ 0 := by
      rw [hc, hw0]; exact mt Polynomial.trailingCoeff_eq_zero.1 hPf
    have hsum : ∀ e, (L310.P0' G a W e).coeff w0 +
        (Polynomial.X ^ (W e) * L310.P1' G a W e).coeff w0 = c := by
      intro e; rw [hc, hPfdef, L310.Pf_split G a W e, Polynomial.coeff_add]
    have key : ∀ e, (L310.P0' G a W e).coeff w0 = 0 ∨
        (Polynomial.X ^ (W e) * L310.P1' G a W e).coeff w0 = 0 := by
      intro e
      by_contra hk
      push_neg at hk
      obtain ⟨hk0, hk1⟩ := hk
      have hP0 : L310.P0' G a W e ≠ 0 := fun h => hk0 (by rw [h, Polynomial.coeff_zero])
      have hP1 : L310.P1' G a W e ≠ 0 := fun h => hk1 (by rw [h, mul_zero, Polynomial.coeff_zero])
      have hb1 : (Polynomial.X ^ (W e) * L310.P1' G a W e).natTrailingDegree =
          (L310.P1' G a W e).natTrailingDegree + W e := by
        rw [mul_comm]; exact Polynomial.natTrailingDegree_mul_X_pow hP1 _
      have hne := hth e hP0 hP1
      have hle0 := Polynomial.natTrailingDegree_le_of_ne_zero hk0
      have hle1 := Polynomial.natTrailingDegree_le_of_ne_zero hk1
      set b0 := (L310.P0' G a W e).natTrailingDegree
      set b1 := (Polynomial.X ^ (W e) * L310.P1' G a W e).natTrailingDegree
      have hXP : Polynomial.X ^ (W e) * L310.P1' G a W e ≠ 0 := fun h => hk1 (by rw [h, Polynomial.coeff_zero])
      rcases lt_or_gt_of_ne (show b0 ≠ b1 by omega) with hlt | hlt
      · have hcoef : Pf.coeff b0 ≠ 0 := by
          rw [hPfdef, L310.Pf_split G a W e, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, add_zero]
          exact mt Polynomial.trailingCoeff_eq_zero.1 hP0
        have := Polynomial.natTrailingDegree_le_of_ne_zero hcoef
        omega
      · have hcoef : Pf.coeff b1 ≠ 0 := by
          rw [hPfdef, L310.Pf_split G a W e, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_add]
          exact mt Polynomial.trailingCoeff_eq_zero.1 hXP
        have := Polynomial.natTrailingDegree_le_of_ne_zero hcoef
        omega
    have hmem : ∀ e, e ∈ coefficientMatching G a W w0 ↔ (P0 G a W e).coeff w0 = 0 := by
      intro e
      simp only [coefficientMatching, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [L310.cw_eq, L310.P0_eq]
    refine ⟨?_, hmem⟩
    intro v
    have hrow := congrArg (fun p => Polynomial.coeff p w0) (L310.row G a W v)
    simp only [Polynomial.finsetSum_coeff] at hrow
    have hterm : ∀ e, (Polynomial.X ^ (W e) * L310.P1' G a W e).coeff w0 =
        if (L310.P0' G a W e).coeff w0 = 0 then c else 0 := by
      intro e
      have h1 := hsum e
      split_ifs with h
      · rw [h, zero_add] at h1; exact h1
      · exact (key e).resolve_left h
    simp only [hterm] at hrow
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hc, Finset.filter_filter] at hrow
    have hcard : (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
        (L310.P0' G a W e).coeff w0 = 0)).card = 1 := by
      have : ((Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
          (L310.P0' G a W e).coeff w0 = 0)).card : ℚ) * c = 1 * c := by rw [hrow, one_mul]
      exact_mod_cast mul_right_cancel₀ hc0 this
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hcard
    refine ⟨e, ?_, ?_⟩
    · have : e ∈ Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
          (L310.P0' G a W e).coeff w0 = 0) := by rw [he]; exact Finset.mem_singleton_self e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨(hmem e).2 (by rw [L310.P0_eq]; exact this.2), this.1⟩
    · rintro g ⟨hg1, hg2⟩
      have : g ∈ Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧
          (L310.P0' G a W e).coeff w0 = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hg2, by rw [← L310.P0_eq]; exact (hmem g).1 hg1⟩
      rw [he] at this; exact Finset.mem_singleton.1 this
