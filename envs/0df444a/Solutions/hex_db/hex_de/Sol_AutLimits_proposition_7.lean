-- Prove2me | solution 1 for AutLimits.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:07:30.365734+00:00
-- url     : https://prove2.me/submissions/37cf644a-a55d-4ce0-8efd-e3c0a1a03d79

import Mathlib
import Definitions.hex_e1.hex_52.Def_AutLimits_FlaggedIsometry

set_option autoImplicit false

open Matrix Pointwise
namespace AutLimits

def colv (n c m : ℕ) : ZMod 2 :=
  if c < n then (if m = 2*c ∨ m = 2*c+1 then 1 else 0)
  else if c < 2*n then (if m = 2*n ∨ m ≤ 2*(c-n) then 1 else 0)
  else 1

def Bn (n c d : ℕ) : ZMod 2 :=
  if c = 2*n ∧ d = 2*n then 1 else if c < 2*n ∧ d < 2*n ∧ (c+n=d ∨ d+n=c) then 1 else 0

lemma ite_mul_ite' (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ZMod 2) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  split_ifs <;> simp_all

lemma card_zmod (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (n : ℕ) (hS : S = Finset.range (2*n+1)):
    ∑ m ∈ S, (if p m then (1 : ZMod 2) else 0) = (((Finset.range (2*n+1)).filter p).card : ℕ) := by
  subst hS
  rw [Finset.sum_boole]

lemma cast2 (k : ℕ) : ((2*k : ℕ) : ZMod 2) = 0 := by
  push_cast
  have : (2 : ZMod 2) = 0 := by decide
  simp [this]

lemma Bn_comm (n c d : ℕ) : Bn n c d = Bn n d c := by
  unfold Bn
  by_cases h1 : c = 2*n ∧ d = 2*n
  · simp [h1]
  · have h1' : ¬ (d = 2*n ∧ c = 2*n) := fun h => h1 ⟨h.2, h.1⟩
    rw [if_neg h1, if_neg h1']
    by_cases h2 : c < 2*n ∧ d < 2*n ∧ (c+n=d ∨ d+n=c)
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

lemma dot_aa (n i j : ℕ) (hi : i < n) (hj : j < n) :
    ∑ m ∈ Finset.range (2*n+1), colv n i m * colv n j m = Bn n i j := by
  simp only [colv, hi, hj, if_true, ite_mul_ite', Bn]
  rw [card_zmod _ _ n rfl]
  by_cases h : i = j
  · subst h
    have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ (m = 2*i ∨ m = 2*i+1)) = {2*i, 2*i+1} := by
      ext m; simp; omega
    rw [this, Finset.card_pair (by omega)]
    have h1 : ¬ (i = 2*n ∧ i = 2*n) := by omega
    have h2 : ¬ (i < 2*n ∧ i < 2*n ∧ (i+n=i ∨ i+n=i)) := by omega
    rw [if_neg h1, if_neg h2]
    exact cast2 1
  · have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ (m = 2*j ∨ m = 2*j+1)) = ∅ := by
      ext m; simp; omega
    rw [this]
    have h1 : ¬ (i = 2*n ∧ j = 2*n) := by omega
    have h2 : ¬ (i < 2*n ∧ j < 2*n ∧ (i+n=j ∨ j+n=i)) := by omega
    rw [if_neg h1, if_neg h2]; simp

lemma dot_ab (n i j : ℕ) (hi : i < n) (hj : n ≤ j) (hj2 : j < 2*n) :
    ∑ m ∈ Finset.range (2*n+1), colv n i m * colv n j m = Bn n i j := by
  have hj' : ¬ j < n := by omega
  simp only [colv, hi, hj', hj2, if_true, if_false, ite_mul_ite', Bn]
  rw [card_zmod _ _ n rfl]
  have h1 : ¬ (i = 2*n ∧ j = 2*n) := by omega
  rw [if_neg h1]
  rcases lt_trichotomy (i + n) j with h | h | h
  · have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ (m = 2*n ∨ m ≤ 2*(j-n))) = {2*i, 2*i+1} := by
      ext m; simp; omega
    have h2 : ¬ (i<2*n ∧ True ∧ (i+n=j ∨ j+n=i)) := by rintro ⟨h1, -, h3⟩; omega
    rw [this, Finset.card_pair (by omega), if_neg h2]
    exact cast2 1
  · have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ (m = 2*n ∨ m ≤ 2*(j-n))) = {2*i} := by
      ext m; simp; omega
    have h2 : (i<2*n ∧ True ∧ (i+n=j ∨ j+n=i)) := ⟨by omega, trivial, by omega⟩
    rw [this, if_pos h2]; simp
  · have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ (m = 2*n ∨ m ≤ 2*(j-n))) = ∅ := by
      ext m; simp; omega
    have h2 : ¬ (i<2*n ∧ True ∧ (i+n=j ∨ j+n=i)) := by rintro ⟨h1, -, h3⟩; omega
    rw [this, if_neg h2]; simp

lemma dot_au (n i : ℕ) (hi : i < n) :
    ∑ m ∈ Finset.range (2*n+1), colv n i m * colv n (2*n) m = Bn n i (2*n) := by
  have hj' : ¬ 2*n < n := by omega
  have hj2 : ¬ 2*n < 2*n := by omega
  simp only [colv, hi, hj', hj2, if_true, if_false, mul_one, Bn]
  have : ∀ m ∈ Finset.range (2*n+1), (if m = 2*i ∨ m = 2*i+1 then (1 : ZMod 2) else 0) =
      (if (m = 2*i ∨ m = 2*i+1) ∧ True then 1 else 0) := by intro m _; simp
  rw [Finset.sum_congr rfl this, card_zmod _ _ n rfl]
  have : (Finset.range (2*n+1)).filter (fun m => (m = 2*i ∨ m = 2*i+1) ∧ True) = {2*i, 2*i+1} := by
    ext m; simp; omega
  rw [this, Finset.card_pair (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  exact cast2 1

lemma card_ins (n t : ℕ) (ht : t < n) :
    ((insert (2*n) (Finset.range (2*t+1)) : Finset ℕ).card : ZMod 2) = 0 := by
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
  have := cast2 (t+1)
  rw [show 2*t+1+1 = 2*(t+1) by ring]; exact this

lemma dot_bb (n j k : ℕ) (hj : n ≤ j) (hj2 : j < 2*n) (hk : n ≤ k) (hk2 : k < 2*n) :
    ∑ m ∈ Finset.range (2*n+1), colv n j m * colv n k m = Bn n j k := by
  have hj' : ¬ j < n := by omega
  have hk' : ¬ k < n := by omega
  simp only [colv, hj', hk', hj2, hk2, if_true, if_false, ite_mul_ite', Bn]
  rw [card_zmod _ _ n rfl]
  rw [if_neg (by omega), if_neg (by omega)]
  have : (Finset.range (2*n+1)).filter (fun m => (m = 2*n ∨ m ≤ 2*(j-n)) ∧ (m = 2*n ∨ m ≤ 2*(k-n))) = insert (2*n) (Finset.range (2*(min (j-n) (k-n))+1)) := by
    ext m; simp; omega
  rw [this]
  exact card_ins n _ (by omega)

lemma dot_bu (n j : ℕ) (hj : n ≤ j) (hj2 : j < 2*n) :
    ∑ m ∈ Finset.range (2*n+1), colv n j m * colv n (2*n) m = Bn n j (2*n) := by
  have hj' : ¬ j < n := by omega
  have hj3 : ¬ 2*n < n := by omega
  have hj4 : ¬ 2*n < 2*n := by omega
  simp only [colv, hj', hj2, hj3, hj4, if_true, if_false, mul_one]
  unfold Bn
  have : ∀ m ∈ Finset.range (2*n+1), (if m = 2*n ∨ m ≤ 2*(j-n) then (1 : ZMod 2) else 0) =
      (if (m = 2*n ∨ m ≤ 2*(j-n)) ∧ True then 1 else 0) := by intro m _; simp
  rw [Finset.sum_congr rfl this, card_zmod _ _ n rfl]
  have e1 : ¬ (j = 2*n ∧ 2*n = 2*n) := by omega
  have e2 : ¬ (j < 2*n ∧ 2*n < 2*n ∧ (j+n=2*n ∨ 2*n+n=j)) := by omega
  rw [if_neg e1, if_neg e2]
  have : (Finset.range (2*n+1)).filter (fun m => (m = 2*n ∨ m ≤ 2*(j-n)) ∧ True) = insert (2*n) (Finset.range (2*(j-n)+1)) := by
    ext m; simp; omega
  rw [this]
  exact card_ins n _ (by omega)

lemma dot_uu (n : ℕ) :
    ∑ m ∈ Finset.range (2*n+1), colv n (2*n) m * colv n (2*n) m = Bn n (2*n) (2*n) := by
  have h3 : ¬ 2*n < n := by omega
  have h4 : ¬ 2*n < 2*n := by omega
  simp only [colv, h3, h4, if_false, mul_one, Finset.sum_const, Finset.card_range, Bn]
  rw [if_pos ⟨trivial, trivial⟩]
  simp only [nsmul_eq_mul, mul_one]
  have := cast2 n
  have e : ((2*n+1 : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_add, this]; simp
  push_cast at e ⊢
  exact e

lemma dot_all (n c d : ℕ) (hc : c < 2*n+1) (hd : d < 2*n+1) :
    ∑ m ∈ Finset.range (2*n+1), colv n c m * colv n d m = Bn n c d := by
  have sw : ∀ c d, ∑ m ∈ Finset.range (2*n+1), colv n c m * colv n d m
      = ∑ m ∈ Finset.range (2*n+1), colv n d m * colv n c m := fun c d =>
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  have key : ∀ c d, c < 2*n+1 → d < 2*n+1 → c ≤ d →
      ∑ m ∈ Finset.range (2*n+1), colv n c m * colv n d m = Bn n c d := by
    intro c d hc hd hcd
    by_cases h1 : c < n
    · by_cases h2 : d < n
      · exact dot_aa n c d h1 h2
      · by_cases h3 : d < 2*n
        · exact dot_ab n c d h1 (by omega) h3
        · have : d = 2*n := by omega
          subst this; exact dot_au n c h1
    · by_cases h2 : c < 2*n
      · by_cases h3 : d < 2*n
        · exact dot_bb n c d (by omega) h2 (by omega) h3
        · have : d = 2*n := by omega
          subst this; exact dot_bu n c (by omega) h2
      · have : c = 2*n := by omega
        have : d = 2*n := by omega
        subst_vars; exact dot_uu n
  rcases le_total c d with h | h
  · exact key c d hc hd h
  · rw [sw, Bn_comm]; exact key d c hd hc h


abbrev SI (n : ℕ) := Fin (2*n) ⊕ Fin 1

def eqv (n : ℕ) : SI n ≃ Fin (2*n+1) := finSumFinEquiv

def Om (n : ℕ) : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2) :=
  Matrix.of fun i j => if (i:ℕ) + n = j ∨ (j:ℕ) + n = i then 1 else 0

def sig (n : ℕ) (i : Fin (2*n)) : Fin (2*n) :=
  ⟨if (i:ℕ) < n then i + n else i - n, by have := i.2; split_ifs <;> omega⟩

lemma sig_sig (n : ℕ) (i : Fin (2*n)) : sig n (sig n i) = i := by
  apply Fin.ext
  have := i.2
  simp only [sig]
  split_ifs <;> simp_all <;> omega

lemma Om_eq (n : ℕ) (i k : Fin (2*n)) : Om n i k = if k = sig n i then 1 else 0 := by
  have := i.2; have := k.2
  simp only [Om, Matrix.of_apply, sig, Fin.ext_iff]
  by_cases h : (i:ℕ) < n
  · simp only [h, if_true]
    by_cases h2 : (i:ℕ) + n = k
    · simp [h2]
    · have : ¬ ((k:ℕ) + n = i) := by omega
      simp [h2, this]; omega
  · simp only [h, if_false]
    by_cases h2 : (k:ℕ) + n = i
    · simp [h2]; omega
    · have : ¬ ((i:ℕ) + n = k) := by omega
      simp [h2, this]; omega

lemma Om_mul_Om (n : ℕ) : Om n * Om n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Om_eq, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (sig n i)]
  · simp [sig_sig, eq_comm]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Om_symm (n : ℕ) : (Om n)ᵀ = Om n := by
  ext i j
  simp only [Matrix.transpose_apply, Om]
  simp only [Matrix.of_apply]
  by_cases h : (j:ℕ) + n = i ∨ (i:ℕ) + n = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma Om_alt (n : ℕ) (v : Fin (2*n) → ZMod 2) : v ⬝ᵥ (Om n *ᵥ v) = 0 := by
  have h1 : ∀ i, (Om n *ᵥ v) i = v (sig n i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Om_eq]
    simp [ite_mul]
  simp only [dotProduct, h1]
  apply Finset.sum_involution (fun i _ => sig n i)
  · intro i _
    rw [sig_sig, mul_comm]
    have : (v i * v (sig n i) + v i * v (sig n i) : ZMod 2) = 0 := by
      generalize v i * v (sig n i) = x
      revert x; decide
    simpa [mul_comm] using this
  · intro i _ hne heq
    exfalso
    have h3 : (sig n i : ℕ) = i := by rw [heq]
    simp only [sig] at h3
    have h4 := i.2
    split_ifs at h3 <;> omega
  · intro i _; exact Finset.mem_univ _
  · intro i _; exact sig_sig n i


def Pm (n : ℕ) : Matrix (SI n) (SI n) (ZMod 2) :=
  Matrix.of fun m c => colv n (eqv n c) (eqv n m)

def Bm (n : ℕ) : Matrix (SI n) (SI n) (ZMod 2) := Matrix.fromBlocks (Om n) 0 0 1

lemma eqv_inl (n : ℕ) (i : Fin (2*n)) : ((eqv n (Sum.inl i) : Fin (2*n+1)) : ℕ) = i := by
  simp [eqv]

lemma eqv_inr (n : ℕ) (a : Fin 1) : ((eqv n (Sum.inr a) : Fin (2*n+1)) : ℕ) = 2*n := by
  have : a = 0 := Subsingleton.elim _ _
  subst this
  simp [eqv]

lemma Bm_eq (n : ℕ) (c d : SI n) : Bm n c d = Bn n (eqv n c) (eqv n d) := by
  rcases c with i | a <;> rcases d with j | b
  · simp only [Bm, Matrix.fromBlocks_apply₁₁, eqv_inl, Bn, Om]
    have := i.2; have := j.2
    simp only [Matrix.of_apply]
    have e1 : ¬ ((i:ℕ) = 2*n ∧ (j:ℕ) = 2*n) := by omega
    by_cases h : (i:ℕ) + n = j ∨ (j:ℕ) + n = i
    · have e2 : (i:ℕ) < 2*n ∧ (j:ℕ) < 2*n ∧ ((i:ℕ) + n = j ∨ (j:ℕ) + n = i) := ⟨by omega, by omega, h⟩
      simp only [e1, e2, h, if_true, if_false]
      simp
    · have e2 : ¬ ((i:ℕ) < 2*n ∧ (j:ℕ) < 2*n ∧ ((i:ℕ) + n = j ∨ (j:ℕ) + n = i)) := by tauto
      simp only [e1, e2, h, if_true, if_false]
      simp
  · simp only [Bm, Matrix.fromBlocks_apply₁₂, eqv_inl, eqv_inr, Bn]
    have := i.2
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  · simp only [Bm, Matrix.fromBlocks_apply₂₁, eqv_inl, eqv_inr, Bn]
    have := j.2
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  · have : a = 0 := Subsingleton.elim _ _
    have : b = 0 := Subsingleton.elim _ _
    subst_vars
    simp [Bm, eqv_inr, Bn]

lemma PtP (n : ℕ) : (Pm n)ᵀ * Pm n = Bm n := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pm, Matrix.of_apply]
  rw [Bm_eq]
  have := Equiv.sum_comp (eqv n) (fun x => colv n (eqv n c) x * colv n (eqv n d) x)
  rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun x => colv n (eqv n c) x * colv n (eqv n d) x) (2*n+1)]
  exact dot_all n _ _ (eqv n c).2 (eqv n d).2

lemma Bm_symm (n : ℕ) : (Bm n)ᵀ = Bm n := by
  simp [Bm, Matrix.fromBlocks_transpose, Om_symm]

lemma Bm_sq (n : ℕ) : Bm n * Bm n = 1 := by
  simp [Bm, Matrix.fromBlocks_multiply, Om_mul_Om]


lemma Om_diag (n : ℕ) (i : Fin (2*n)) : Om n i i = 0 := by
  have := i.2
  simp only [Om, Matrix.of_apply]
  rw [if_neg]; omega

lemma alt_diag (n : ℕ) {m : Type} [Fintype m] (A : Matrix (Fin (2*n)) m (ZMod 2)) (i : m) :
    (Aᵀ * Om n * A) i i = 0 := by
  have := Om_alt n (fun p => A p i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec] at this ⊢
  rw [← this]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma sq_zmod (x : ZMod 2) (h : x * x = 0) : x = 0 := by
  revert x; decide

lemma sq_zmod1 (x : ZMod 2) (h : x * x = 1) : x = 1 := by
  revert x; decide

lemma block_form (n : ℕ) (h : Matrix (SI n) (SI n) (ZMod 2)) (hh : hᵀ * Bm n * h = Bm n) :
    h = Matrix.fromBlocks (h.toBlocks₁₁) 0 0 1 ∧
      (h.toBlocks₁₁)ᵀ * Om n * (h.toBlocks₁₁) = Om n := by
  obtain ⟨A, b, c, d, rfl⟩ : ∃ A b c d, h = Matrix.fromBlocks A b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks h).symm⟩
  have e11 := congrArg Matrix.toBlocks₁₁ hh
  have e12 := congrArg Matrix.toBlocks₁₂ hh
  have e22 := congrArg Matrix.toBlocks₂₂ hh
  simp [Bm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at e11 e12 e22
  have hc : c = 0 := by
    ext a i
    have := congrFun (congrFun e11 i) i
    rw [Matrix.add_apply, alt_diag, Om_diag, zero_add] at this
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp [Matrix.mul_apply] at this
    simpa using this
  have hd : d = 1 := by
    have := congrFun (congrFun e22 0) 0
    rw [Matrix.add_apply, alt_diag, zero_add] at this
    simp [Matrix.mul_apply] at this
    have h1 := this
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    simpa using h1
  subst hc; subst hd
  simp only [Matrix.toBlocks_fromBlocks₁₁]
  simp at e11 e12
  refine ⟨?_, e11⟩
  have hinv : (Om n * A * Om n) * Aᵀ = 1 := by
    apply mul_eq_one_comm.mp
    calc Aᵀ * (Om n * A * Om n) = (Aᵀ * Om n * A) * Om n := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [e11, Om_mul_Om]
  have hb : b = 0 := by
    have h1 : Om n * b = 0 := by
      calc Om n * b = ((Om n * A * Om n) * Aᵀ) * (Om n * b) := by rw [hinv, Matrix.one_mul]
        _ = (Om n * A * Om n) * (Aᵀ * Om n * b) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [e12, Matrix.mul_zero]
    calc b = (Om n * Om n) * b := by rw [Om_mul_Om, Matrix.one_mul]
      _ = Om n * (Om n * b) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero]
  rw [hb]


def Qm (n : ℕ) : Matrix (SI n) (SI n) (ZMod 2) := Bm n * (Pm n)ᵀ

lemma Qm_Pm (n : ℕ) : Qm n * Pm n = 1 := by
  rw [Qm, Matrix.mul_assoc, PtP, Bm_sq]

lemma Pm_Qm (n : ℕ) : Pm n * Qm n = 1 := mul_eq_one_comm.mp (Qm_Pm n)

def Fm (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2) :=
  (Qm n * A * Pm n).toBlocks₁₁

def Psi (n : ℕ) (M : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) : Matrix (SI n) (SI n) (ZMod 2) :=
  Pm n * Matrix.fromBlocks M 0 0 1 * Qm n

lemma conjO (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) (hA : Aᵀ * A = 1) :
    (Qm n * A * Pm n)ᵀ * Bm n * (Qm n * A * Pm n) = Bm n := by
  have hQt : (Qm n)ᵀ = Pm n * Bm n := by simp [Qm, Matrix.transpose_mul, Bm_symm]
  have k1 : Pm n * Bm n * Bm n * Qm n = 1 := by
    rw [Matrix.mul_assoc _ (Bm n) (Bm n), Bm_sq, Matrix.mul_one, Pm_Qm]
  calc (Qm n * A * Pm n)ᵀ * Bm n * (Qm n * A * Pm n)
      = (Pm n)ᵀ * Aᵀ * (Pm n * Bm n * Bm n * Qm n) * A * Pm n := by
        simp only [Matrix.transpose_mul, hQt, Matrix.mul_assoc]
    _ = Bm n := by
        rw [k1, Matrix.mul_one, Matrix.mul_assoc _ Aᵀ A, hA, Matrix.mul_one, PtP]

lemma Fm_spec (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) (hA : Aᵀ * A = 1) :
    Qm n * A * Pm n = Matrix.fromBlocks (Fm n A) 0 0 1 ∧ (Fm n A)ᵀ * Om n * Fm n A = Om n :=
  block_form n _ (conjO n A hA)

lemma Psi_Fm (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) (hA : Aᵀ * A = 1) :
    Psi n (Fm n A) = A := by
  rw [Psi, ← (Fm_spec n A hA).1]
  calc Pm n * (Qm n * A * Pm n) * Qm n = (Pm n * Qm n) * A * (Pm n * Qm n) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [Pm_Qm, Matrix.one_mul, Matrix.mul_one]

lemma Fm_Psi (n : ℕ) (M : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) :
    Fm n (Psi n M) = M := by
  rw [Fm, Psi]
  have : Qm n * (Pm n * Matrix.fromBlocks M 0 0 1 * Qm n) * Pm n = Matrix.fromBlocks M 0 0 1 := by
    calc Qm n * (Pm n * Matrix.fromBlocks M 0 0 1 * Qm n) * Pm n
        = (Qm n * Pm n) * Matrix.fromBlocks M 0 0 1 * (Qm n * Pm n) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Qm_Pm, Matrix.one_mul, Matrix.mul_one]
  rw [this]; simp

lemma Psi_orth (n : ℕ) (M : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2))
    (hM : Mᵀ * Om n * M = Om n) : (Psi n M)ᵀ * Psi n M = 1 := by
  have hQt : (Qm n)ᵀ = Pm n * Bm n := by simp [Qm, Matrix.transpose_mul, Bm_symm]
  have hX : (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))ᵀ * Bm n *
      Matrix.fromBlocks M 0 0 1 = Bm n := by
    simp [Bm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hM]
  calc (Psi n M)ᵀ * Psi n M
      = Pm n * Bm n * ((Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))ᵀ * ((Pm n)ᵀ * Pm n) *
          Matrix.fromBlocks M 0 0 1) * Qm n := by
        simp only [Psi, Matrix.transpose_mul, hQt, Matrix.mul_assoc]
    _ = 1 := by
        rw [PtP, hX]
        calc Pm n * Bm n * Bm n * Qm n = Pm n * (Bm n * Bm n) * Qm n := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Bm_sq, Matrix.mul_one, Pm_Qm]

lemma Fm_mul (n : ℕ) (A A' : Matrix (SI n) (SI n) (ZMod 2)) (hA : Aᵀ * A = 1) (hA' : A'ᵀ * A' = 1) :
    Fm n (A * A') = Fm n A * Fm n A' := by
  have : Qm n * (A * A') * Pm n = (Qm n * A * Pm n) * (Qm n * A' * Pm n) := by
    calc Qm n * (A * A') * Pm n = Qm n * A * (Pm n * Qm n) * A' * Pm n := by
          rw [Pm_Qm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Fm, this, (Fm_spec n A hA).1, (Fm_spec n A' hA').1]
  simp [Matrix.fromBlocks_multiply]

lemma Fm_one (n : ℕ) : Fm n 1 = 1 := by
  rw [Fm, Matrix.mul_one, Qm_Pm]
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

lemma Psi_mul (n : ℕ) (M M' : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) :
    Psi n M * Psi n M' = Psi n (M * M') := by
  simp only [Psi]
  calc Pm n * Matrix.fromBlocks M 0 0 1 * Qm n * (Pm n * Matrix.fromBlocks M' 0 0 1 * Qm n)
      = Pm n * Matrix.fromBlocks M 0 0 1 * (Qm n * Pm n) * Matrix.fromBlocks M' 0 0 1 * Qm n := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Qm_Pm, Matrix.mul_one, Matrix.mul_assoc _ (Matrix.fromBlocks M 0 0 1)]
        simp [Matrix.fromBlocks_multiply]

lemma Psi_one (n : ℕ) : Psi n 1 = 1 := by
  simp [Psi, Pm_Qm]


lemma smul_univ' {G V : Type} [Group G] [MulAction G V] (g : G) : g • (Set.univ : Set V) = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨g⁻¹ • x, trivial, smul_inv_smul g x⟩

lemma mem_pres_univ {G V F : Type} [Group G] [MulAction G V] (β : V → V → F) (g : G) :
    g ∈ preservingOn Set.univ β ↔ ∀ v w, β (g • v) (g • w) = β v w := by
  constructor
  · rintro ⟨_, h⟩ v w
    exact h v trivial w trivial
  · intro h
    exact ⟨smul_univ' g, fun v _ w _ => h v w⟩

lemma dot_tr {m : Type} [Fintype m] (M : Matrix m m (ZMod 2)) (v y : m → ZMod 2) :
    (M *ᵥ v) ⬝ᵥ y = v ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma mat_ext_dot {m : Type} [Fintype m] [DecidableEq m] (Y Z : Matrix m m (ZMod 2))
    (h : ∀ v w, v ⬝ᵥ (Y *ᵥ w) = v ⬝ᵥ (Z *ᵥ w)) : Y = Z := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

lemma form_iff {m : Type} [Fintype m] [DecidableEq m] (X M : Matrix m m (ZMod 2)) :
    (∀ v w, (M *ᵥ v) ⬝ᵥ (X *ᵥ (M *ᵥ w)) = v ⬝ᵥ (X *ᵥ w)) ↔ Mᵀ * X * M = X := by
  constructor
  · intro h
    apply mat_ext_dot
    intro v w
    have := h v w
    rw [dot_tr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    rw [← Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  · intro h v w
    rw [dot_tr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]


lemma dotForm_eq (k : ℕ) (v w : Fin k → ZMod 2) : midDotForm 0 k v w = v ⬝ᵥ w := by
  simp [midDotForm, dotProduct]

lemma spForm_eq (n : ℕ) (v w : Fin (2*n) → ZMod 2) : midSpForm 0 (2*n) v w = v ⬝ᵥ (Om n *ᵥ w) := by
  have hk : (2*n - 2*0)/2 = n := by omega
  simp only [midSpForm, hk, Om, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hi := i.2; have hj := j.2
  simp only [Matrix.of_apply]
  by_cases h : (i:ℕ) + n = j ∨ (j:ℕ) + n = i
  · rw [if_pos h, if_pos ⟨by omega, by omega, by omega, by omega, h⟩]; ring
  · rw [if_neg h, if_neg (by tauto)]; simp

lemma OGL_mem (n : ℕ) (g : GLk (2*n+1)) :
    g ∈ OGL (2*n+1) ↔ (g : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2))ᵀ * g = 1 := by
  rw [OGL, mem_pres_univ]
  have := form_iff (1 : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) (g : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2))
  simp only [Matrix.one_mulVec, Matrix.mul_one] at this
  rw [← this]
  simp only [dotForm_eq]
  rfl

lemma SpGL_mem (n : ℕ) (g : GLk (2*n)) :
    g ∈ SpGL (2*n) ↔ (g : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2))ᵀ * Om n * g = Om n := by
  rw [SpGL, mem_pres_univ, ← form_iff]
  simp only [spForm_eq]
  rfl

def rx (n : ℕ) (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) : Matrix (SI n) (SI n) (ZMod 2) :=
  A.submatrix (eqv n) (eqv n)

def unrx (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2) :=
  A.submatrix (eqv n).symm (eqv n).symm

lemma rx_mul (n : ℕ) (A B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) :
    rx n (A * B) = rx n A * rx n B := by
  simp [rx, Matrix.submatrix_mul_equiv]

lemma rx_one (n : ℕ) : rx n (1 : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) = 1 := by
  simp [rx, Matrix.submatrix_one_equiv]

lemma rx_transpose (n : ℕ) (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) :
    rx n Aᵀ = (rx n A)ᵀ := by
  simp [rx, Matrix.transpose_submatrix]

lemma rx_unrx (n : ℕ) (A : Matrix (SI n) (SI n) (ZMod 2)) : rx n (unrx n A) = A := by
  ext i j; simp [rx, unrx]

lemma unrx_rx (n : ℕ) (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) : unrx n (rx n A) = A := by
  ext i j; simp [rx, unrx]

lemma rx_inj (n : ℕ) {A B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)} (h : rx n A = rx n B) : A = B := by
  rw [← unrx_rx n A, h, unrx_rx]

lemma OGL_mem' (n : ℕ) (g : GLk (2*n+1)) :
    g ∈ OGL (2*n+1) ↔ (rx n (g : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)))ᵀ * rx n g = 1 := by
  rw [OGL_mem, ← rx_transpose, ← rx_mul, ← rx_one]
  constructor
  · intro h; rw [h]
  · exact rx_inj n


lemma OGL_orth (n : ℕ) (g : OGL (2*n+1)) :
    (rx n ((g : GLk (2*n+1)) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)))ᵀ *
      rx n ((g : GLk (2*n+1)) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)) = 1 :=
  (OGL_mem' n g.1).mp g.2

def phiM (n : ℕ) : OGL (2*n+1) →* Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2) where
  toFun g := Fm n (rx n ((g : GLk (2*n+1)) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2)))
  map_one' := by
    simp [rx_one, Fm_one]
  map_mul' g h := by
    simp only [Subgroup.coe_mul, Units.val_mul, rx_mul]
    exact Fm_mul n _ _ (OGL_orth n g) (OGL_orth n h)

lemma phiM_mem (n : ℕ) (g : OGL (2*n+1)) :
    (MonoidHom.toHomUnits (phiM n) g : GLk (2*n)) ∈ SpGL (2*n) := by
  rw [SpGL_mem]
  exact (Fm_spec n _ (OGL_orth n g)).2

def phi (n : ℕ) : OGL (2*n+1) →* SpGL (2*n) :=
  (MonoidHom.toHomUnits (phiM n)).codRestrict (SpGL (2*n)) (phiM_mem n)

lemma phi_val (n : ℕ) (g : OGL (2*n+1)) :
    (((phi n g : SpGL (2*n)) : GLk (2*n)) : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) =
      Fm n (rx n ((g : GLk (2*n+1)) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) (ZMod 2))) := rfl

lemma phi_inj (n : ℕ) : Function.Injective (phi n) := by
  intro g g' h
  have h1 := congrArg (fun x : SpGL (2*n) => (((x : GLk (2*n)) : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)))) h
  simp only [phi_val] at h1
  have h2 := Psi_Fm n _ (OGL_orth n g)
  have h3 := Psi_Fm n _ (OGL_orth n g')
  rw [h1, h3] at h2
  apply Subtype.ext
  apply Units.ext
  exact rx_inj n h2.symm

lemma phi_surj (n : ℕ) : Function.Surjective (phi n) := by
  intro m
  have hm := (SpGL_mem n m.1).mp m.2
  set M : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2) := (m.1 : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) with hM
  set M' : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2) := ((m.1⁻¹ : GLk (2*n)) : Matrix (Fin (2*n)) (Fin (2*n)) (ZMod 2)) with hM'
  have hm' := (SpGL_mem n m.1⁻¹).mp (m⁻¹).2
  have h1 : M * M' = 1 := by simp [hM, hM']
  have h2 : M' * M = 1 := by simp [hM, hM']
  let g0 : GLk (2*n+1) := ⟨unrx n (Psi n M), unrx n (Psi n M'), ?_, ?_⟩
  · have hg0 : g0 ∈ OGL (2*n+1) := by
      rw [OGL_mem']
      show (rx n (unrx n (Psi n M)))ᵀ * rx n (unrx n (Psi n M)) = 1
      rw [rx_unrx]; exact Psi_orth n M hm
    refine ⟨⟨g0, hg0⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    show Fm n (rx n (unrx n (Psi n M))) = M
    rw [rx_unrx, Fm_Psi]
  · apply rx_inj
    rw [rx_mul, rx_unrx, rx_unrx, Psi_mul, h1, Psi_one, rx_one]
  · apply rx_inj
    rw [rx_mul, rx_unrx, rx_unrx, Psi_mul, h2, Psi_one, rx_one]

theorem main_equiv (n : ℕ) : Nonempty (OGL (2*n+1) ≃* SpGL (2*n)) :=
  ⟨MulEquiv.ofBijective (phi n) ⟨phi_inj n, phi_surj n⟩⟩

theorem main (s : ℕ) (hs : Odd s) : Nonempty (OGL s ≃* SpGL (s - 1)) := by
  obtain ⟨n, rfl⟩ := hs
  have : 2 * n + 1 - 1 = 2 * n := by omega
  rw [this]
  exact main_equiv n

end AutLimits

theorem solution (s : ℕ) (hs : Odd s) : Nonempty (AutLimits.OGL s ≃* AutLimits.SpGL (s - 1)) :=
  AutLimits.main s hs
