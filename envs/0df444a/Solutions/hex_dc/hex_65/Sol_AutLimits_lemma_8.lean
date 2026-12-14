-- Prove2me | solution 1 for AutLimits.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:18:28.183887+00:00
-- url     : https://prove2.me/submissions/a3938fc5-a61e-4a2f-82d2-fe3e04530621

import Mathlib
import Definitions.hex_e1.hex_52.Def_AutLimits_FlaggedIsometry
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials

set_option autoImplicit false

open Matrix Pointwise Polynomial

open AutLimits

namespace P2M_dc6584d6

noncomputable abbrev f1 : (ZMod 2)[X] := X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1
noncomputable abbrev f2 : (ZMod 2)[X] := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1

instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

lemma cyc : cyclotomic 17 (ZMod 2) = f1 * f2 := by
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring_nf
  reduce_mod_char

lemma f1_deg : f1.natDegree = 8 := by
  unfold f1
  compute_degree!

lemma f2_deg : f2.natDegree = 8 := by
  unfold f2
  compute_degree!

lemma not_dvd : ¬ 2 ∣ 17 := by norm_num

lemma order8 : orderOf (ZMod.unitOfCoprime 2
    ((Nat.prime_two).coprime_iff_not_dvd.mpr not_dvd) : (ZMod 17)ˣ) = 8 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 2)
    (x := (ZMod.unitOfCoprime 2 ((Nat.prime_two).coprime_iff_not_dvd.mpr not_dvd) : (ZMod 17)ˣ))
    ?_ ?_
  · simpa using h
  · rw [Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    decide
  · rw [Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    decide

lemma f1_irr : Irreducible f1 := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree not_dvd
  · rw [cyc]; exact dvd_mul_right _ _
  · rw [f1_deg, order8]

lemma f2_irr : Irreducible f2 := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree not_dvd
  · rw [cyc]; exact dvd_mul_left _ _
  · rw [f2_deg, order8]

def g8 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,0,0,0,1,0,0,0; 0,0,0,0,0,1,0,0; 0,0,0,0,0,0,1,0; 0,0,0,0,0,0,0,1;
     1,0,0,0,0,0,0,1; 0,1,0,0,0,0,1,1; 0,0,1,0,0,1,1,0; 0,0,0,1,1,1,0,1]

def g8inv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,0,0,1,1,0,0,0; 0,0,1,1,0,1,0,0; 0,1,1,0,0,0,1,0; 1,1,0,1,0,0,0,1;
     1,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0; 0,0,1,0,0,0,0,0; 0,0,0,1,0,0,0,0]

def g2 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1,0,0,0,0,0,0,1; 0,1,0,0,0,0,1,1; 0,0,1,0,0,1,1,0; 0,0,0,1,1,1,0,1;
     0,0,0,1,0,1,0,1; 0,0,1,1,1,1,1,1; 0,1,1,0,0,1,1,1; 1,1,0,1,1,1,1,0]

def g3 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,0,0,1,0,1,0,1; 0,0,1,1,1,1,1,1; 0,1,1,0,0,1,1,1; 1,1,0,1,1,1,1,0;
     0,1,0,1,1,1,1,1; 1,1,1,1,1,0,1,0; 0,1,1,1,1,1,1,0; 1,1,1,0,1,0,0,1]

def g4 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,1,0,1,1,1,1,1; 1,1,1,1,1,0,1,0; 0,1,1,1,1,1,1,0; 1,1,1,0,1,0,0,1;
     1,1,1,1,1,1,0,0; 1,0,1,0,1,0,0,0; 1,1,1,0,0,0,1,1; 1,0,0,1,0,0,1,0]

def g5 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1,1,1,1,1,1,0,0; 1,0,1,0,1,0,0,0; 1,1,1,0,0,0,1,1; 1,0,0,1,0,0,1,0;
     1,1,0,0,1,1,0,1; 1,0,0,0,1,0,1,1; 0,0,1,1,0,1,0,1; 0,0,1,0,1,1,1,1]

def g8p8 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,0,1,1,0,1,1,0; 0,0,1,0,1,1,0,1; 1,1,0,1,1,0,1,0; 1,0,1,1,0,1,0,1;
     0,1,1,0,0,1,1,0; 1,1,0,1,1,1,0,1; 1,0,1,0,1,0,1,0; 0,1,0,1,0,1,0,1]

lemma g8_inv : g8 * g8inv = 1 := by decide

lemma g8_inv' : g8inv * g8 = 1 := by decide

lemma g8_pow2 : g8 ^ 2 = g2 := by rw [sq]; decide

lemma g8_pow3 : g8 ^ 3 = g3 := by rw [pow_succ, g8_pow2]; decide

lemma g8_pow4 : g8 ^ 4 = g4 := by rw [pow_succ, g8_pow3]; decide

lemma g8_pow5 : g8 ^ 5 = g5 := by rw [pow_succ, g8_pow4]; decide

lemma g8_pow8 : g8 ^ 8 = g8p8 := by
  rw [show g8 ^ 8 = g8 ^ 4 * g8 ^ 4 by rw [← pow_add], g8_pow4]; decide

lemma g8_aeval : aeval g8 f1 = 0 := by
  simp only [f1, map_add, map_pow, aeval_X, map_one]
  rw [g8_pow8, g8_pow5, g8_pow4, g8_pow3]
  decide

lemma f1_monic : f1.Monic := by
  unfold f1
  monicity!

lemma charpoly_g8 : g8.charpoly = f1 := by
  have hmin : minpoly (ZMod 2) g8 = f1 :=
    (minpoly.eq_of_irreducible_of_monic f1_irr g8_aeval f1_monic).symm
  have hdvd : f1 ∣ g8.charpoly := by
    rw [← hmin]
    exact Matrix.minpoly_dvd_charpoly g8
  have hdeg : g8.charpoly.natDegree ≤ f1.natDegree := by
    have h1 : g8.charpoly.natDegree = 8 := by
      rw [charpoly_natDegree_eq_dim]
      simp
    rw [h1, f1_deg]
  exact eq_of_monic_of_dvd_of_natDegree_le f1_monic (charpoly_monic g8) hdvd hdeg

lemma polyOrder_eq (f : (ZMod 2)[X]) (hirr : Irreducible f) (hdvd : f ∣ cyclotomic 17 (ZMod 2)) :
    polyOrder f = 17 := by
  have h17 : 17 ∈ {r : ℕ | 1 ≤ r ∧ f ∣ X ^ r - 1} :=
    ⟨by norm_num, hdvd.trans (cyclotomic.dvd_X_pow_sub_one 17 _)⟩
  have hge : ∀ r ∈ {r : ℕ | 1 ≤ r ∧ f ∣ X ^ r - 1}, 17 ≤ r := by
    rintro r ⟨hr1, hr⟩
    have : Fact (Irreducible f) := ⟨hirr⟩
    have hroot : IsRoot (cyclotomic 17 (AdjoinRoot f)) (AdjoinRoot.root f) := by
      rw [← map_cyclotomic 17 (algebraMap (ZMod 2) (AdjoinRoot f))]
      obtain ⟨q, hq⟩ := hdvd
      rw [IsRoot, eval_map, hq, eval₂_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root,
        zero_mul]
    have h17' : ((17 : ℕ) : AdjoinRoot f) = 1 := by
      rw [← map_natCast (algebraMap (ZMod 2) (AdjoinRoot f))]
      have : ((17 : ℕ) : ZMod 2) = 1 := by decide
      rw [this, map_one]
    have : NeZero ((17 : ℕ) : AdjoinRoot f) := ⟨by rw [h17']; exact one_ne_zero⟩
    have hprim : IsPrimitiveRoot (AdjoinRoot.root f) 17 := (isRoot_cyclotomic_iff).1 hroot
    have hpow : (AdjoinRoot.root f) ^ r = 1 := by
      have : AdjoinRoot.mk f (X ^ r - 1) = 0 := AdjoinRoot.mk_eq_zero.2 hr
      rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at this
      exact this
    have := hprim.dvd_of_pow_eq_one r hpow
    exact Nat.le_of_dvd (by omega) this
  unfold polyOrder
  exact le_antisymm (Nat.sInf_le h17) (le_csInf ⟨17, h17⟩ hge)

lemma f1_rev : IsSelfReciprocal f1 := by
  unfold IsSelfReciprocal
  ext n
  rw [coeff_reverse, f1_deg]
  rcases le_or_gt n 8 with h | h
  · rw [revAt_le h]
    interval_cases n <;> simp [coeff_X_pow, coeff_one]
  · rw [revAt_eq_self_of_lt h]

lemma f2_rev : IsSelfReciprocal f2 := by
  unfold IsSelfReciprocal
  ext n
  rw [coeff_reverse, f2_deg]
  rcases le_or_gt n 8 with h | h
  · rw [revAt_le h]
    interval_cases n <;> simp [coeff_X_pow, coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt h]

/-- The Gram matrix of `midSpForm 0 k`. -/
def Omk (k : ℕ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => if (i : ℕ) + k / 2 = j ∨ (j : ℕ) + k / 2 = i then 1 else 0

lemma midSpForm_eq (k : ℕ) (v w : Fin k → ZMod 2) :
    midSpForm 0 k v w = v ⬝ᵥ (Omk k *ᵥ w) := by
  unfold midSpForm
  simp only [dotProduct, mulVec, Omk, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := i.isLt
  have hj := j.isLt
  simp only [Nat.zero_le, true_and, add_zero, Nat.mul_zero, Nat.sub_zero, hi, hj]
  split_ifs <;> simp

lemma midDotForm_eq (k : ℕ) (v w : Fin k → ZMod 2) :
    midDotForm 0 k v w = v ⬝ᵥ ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ w) := by
  unfold midDotForm
  simp [dotProduct]

lemma mem_preservingOn {k : ℕ} (β : (Fin k → ZMod 2) → (Fin k → ZMod 2) → ZMod 2)
    (Ω : Matrix (Fin k) (Fin k) (ZMod 2)) (hβ : ∀ v w, β v w = v ⬝ᵥ (Ω *ᵥ w)) (g : GLk k)
    (hg : (g : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ * Ω * g = Ω) :
    g ∈ preservingOn Set.univ β := by
  refine ⟨Set.smul_set_univ, fun v _ w _ => ?_⟩
  show β ((g : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ v)
    ((g : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ w) = β v w
  rw [hβ, hβ, mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    ← dotProduct_mulVec, ← Matrix.mul_assoc, hg]

def rhoF (k : ℕ) (hk : 8 ≤ k) : Fin 8 ⊕ Fin (k - 8) → Fin k
  | Sum.inl a => if (a : ℕ) < 4 then ⟨a, by have := a.isLt; omega⟩
      else ⟨a - 4 + k / 2, by have := a.isLt; omega⟩
  | Sum.inr b => if (b : ℕ) < k / 2 - 4 then ⟨b + 4, by have := b.isLt; omega⟩
      else ⟨b + 8, by have := b.isLt; omega⟩

def rhoInv (k : ℕ) (hk : 8 ≤ k) (j : Fin k) : Fin 8 ⊕ Fin (k - 8) :=
  if h1 : (j : ℕ) < 4 then Sum.inl ⟨j, by omega⟩
  else if h2 : (j : ℕ) < k / 2 then Sum.inr ⟨j - 4, by omega⟩
  else if h3 : (j : ℕ) < k / 2 + 4 then Sum.inl ⟨j - k / 2 + 4, by omega⟩
  else Sum.inr ⟨j - 8, by have := j.isLt; omega⟩

lemma rhoF_inl_val (k : ℕ) (hk : 8 ≤ k) (a : Fin 8) :
    ((rhoF k hk (Sum.inl a) : Fin k) : ℕ) = if (a : ℕ) < 4 then (a : ℕ) else a - 4 + k / 2 := by
  simp only [rhoF]
  split_ifs <;> rfl

lemma rhoF_inr_val (k : ℕ) (hk : 8 ≤ k) (b : Fin (k - 8)) :
    ((rhoF k hk (Sum.inr b) : Fin k) : ℕ) = if (b : ℕ) < k / 2 - 4 then (b : ℕ) + 4 else b + 8 := by
  simp only [rhoF]
  split_ifs <;> rfl

def rho (k : ℕ) (hk : 8 ≤ k) : Fin 8 ⊕ Fin (k - 8) ≃ Fin k where
  toFun := rhoF k hk
  invFun := rhoInv k hk
  left_inv := by
    rintro (a | b)
    · have hj := rhoF_inl_val k hk a
      have ha := a.isLt
      generalize rhoF k hk (Sum.inl a) = j at hj ⊢
      unfold rhoInv
      split_ifs at hj ⊢ <;> (try simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_mk]) <;> omega
    · have hj := rhoF_inr_val k hk b
      have hb := b.isLt
      generalize rhoF k hk (Sum.inr b) = j at hj ⊢
      unfold rhoInv
      split_ifs at hj ⊢ <;> (try simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_mk]) <;> omega
  right_inv := by
    intro j
    have hj := j.isLt
    unfold rhoInv
    split_ifs with h1 h2 h3
    · apply Fin.ext
      rw [rhoF_inl_val]
      simp only [Fin.val_mk]
      split_ifs <;> omega
    · apply Fin.ext
      rw [rhoF_inr_val]
      simp only [Fin.val_mk]
      split_ifs <;> omega
    · apply Fin.ext
      rw [rhoF_inl_val]
      simp only [Fin.val_mk]
      split_ifs <;> omega
    · apply Fin.ext
      rw [rhoF_inr_val]
      simp only [Fin.val_mk]
      split_ifs <;> omega

lemma rho_inl (k : ℕ) (hk : 8 ≤ k) (a : Fin 8) : rho k hk (Sum.inl a) = rhoF k hk (Sum.inl a) :=
  rfl

lemma rho_inr (k : ℕ) (hk : 8 ≤ k) (b : Fin (k - 8)) :
    rho k hk (Sum.inr b) = rhoF k hk (Sum.inr b) := rfl

lemma Omk_pull (k : ℕ) (hk : 8 ≤ k) (he : Even k) :
    (Omk k).submatrix (rho k hk) (rho k hk) = fromBlocks (Omk 8) 0 0
      ((Omk k).submatrix (rho k hk) (rho k hk)).toBlocks₂₂ := by
  obtain ⟨h, hh⟩ := he
  conv_lhs => rw [← fromBlocks_toBlocks ((Omk k).submatrix (rho k hk) (rho k hk))]
  congr 1
  · ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [toBlocks₁₁, Matrix.of_apply, submatrix_apply, Omk, rho_inl, rhoF_inl_val]
    split_ifs <;> first | rfl | (exfalso; omega)
  · ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [toBlocks₁₂, Matrix.of_apply, submatrix_apply, Omk, rho_inl, rho_inr, rhoF_inl_val,
      rhoF_inr_val, Matrix.zero_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  · ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [toBlocks₂₁, Matrix.of_apply, submatrix_apply, Omk, rho_inl, rho_inr, rhoF_inl_val,
      rhoF_inr_val, Matrix.zero_apply]
    split_ifs <;> first | rfl | (exfalso; omega)


lemma g8_sympl : g8ᵀ * Omk 8 * g8 = Omk 8 := by decide

lemma Omk_sub (k : ℕ) (hk : 8 ≤ k) :
    ((Omk k).submatrix (rho k hk) (rho k hk)).submatrix (rho k hk).symm (rho k hk).symm =
      Omk k := by
  rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- The symplectic element in dimension `k`. -/
def gSp (k : ℕ) (hk : 8 ≤ k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (fromBlocks g8 0 0 1 : Matrix (Fin 8 ⊕ Fin (k - 8)) (Fin 8 ⊕ Fin (k - 8)) (ZMod 2)).submatrix
    (rho k hk).symm (rho k hk).symm

def gSpInv (k : ℕ) (hk : 8 ≤ k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (fromBlocks g8inv 0 0 1 : Matrix (Fin 8 ⊕ Fin (k - 8)) (Fin 8 ⊕ Fin (k - 8)) (ZMod 2)).submatrix
    (rho k hk).symm (rho k hk).symm

lemma gSp_mul_inv (k : ℕ) (hk : 8 ≤ k) : gSp k hk * gSpInv k hk = 1 := by
  unfold gSp gSpInv
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp [g8_inv, submatrix_one_equiv]

lemma gSpInv_mul (k : ℕ) (hk : 8 ≤ k) : gSpInv k hk * gSp k hk = 1 := by
  unfold gSp gSpInv
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp [g8_inv', submatrix_one_equiv]

lemma gSp_sympl (k : ℕ) (hk : 8 ≤ k) (he : Even k) :
    (gSp k hk)ᵀ * Omk k * gSp k hk = Omk k := by
  unfold gSp
  rw [← Omk_sub k hk, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  rw [Omk_pull k hk he, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [g8_sympl]

lemma X_sub_one_eq : (X - 1 : (ZMod 2)[X]) = X + 1 := by
  rw [sub_eq_add_neg]
  congr 1
  rw [← C_1, ← C_neg]
  congr 1

lemma gSp_charpoly (k : ℕ) (hk : 8 ≤ k) :
    (gSp k hk).charpoly = (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8) := by
  have : gSp k hk = reindex (rho k hk) (rho k hk)
      (fromBlocks g8 0 0 1 : Matrix (Fin 8 ⊕ Fin (k - 8)) (Fin 8 ⊕ Fin (k - 8)) (ZMod 2)) := rfl
  rw [this, charpoly_reindex, charpoly_fromBlocks_zero₁₂, charpoly_g8, charpoly_one,
    Fintype.card_fin, X_sub_one_eq]

lemma sp_part (k : ℕ) (he : Even k) (hk : 8 ≤ k) :
    ∃ g ∈ SpGL k, (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
      (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8) :=
  ⟨⟨gSp k hk, gSpInv k hk, gSp_mul_inv k hk, gSpInv_mul k hk⟩,
    mem_preservingOn _ (Omk k) (midSpForm_eq k) _ (gSp_sympl k hk he), gSp_charpoly k hk⟩


/-! ### The orthogonal part -/

def P11 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1,0,0,1,0,0,0,1; 1,0,0,1,1,0,0,1; 0,0,0,1,1,0,0,1; 0,1,0,1,0,0,0,0;
     0,1,0,1,0,1,0,0; 0,0,0,1,0,1,0,0; 0,0,1,0,0,0,0,1; 0,0,1,0,0,0,1,1]

def P12 : Matrix (Fin 8) (Fin 1) (ZMod 2) := !![1; 1; 1; 1; 1; 1; 1; 1]

def P21 : Matrix (Fin 1) (Fin 8) (ZMod 2) := !![0,0,0,0,0,0,1,1]

def P22 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]

def Q11 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,1,1,0,0,0,0,0; 0,0,0,0,1,1,0,0; 0,0,0,0,0,0,0,1; 1,1,1,0,0,0,1,1;
     1,1,0,0,0,0,0,0; 0,0,0,1,1,0,0,0; 0,0,0,0,0,0,1,1; 1,1,1,1,1,1,0,0]

def Q12 : Matrix (Fin 8) (Fin 1) (ZMod 2) := !![0; 0; 1; 1; 0; 0; 0; 0]

def Q21 : Matrix (Fin 1) (Fin 8) (ZMod 2) := !![1,1,1,1,1,1,1,1]

def Q22 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]

/-- The index type of the 9-dimensional orthogonal space. -/
abbrev I9 := Fin 8 ⊕ Fin 1

def P9 : Matrix I9 I9 (ZMod 2) := fromBlocks P11 P12 P21 P22

def Q9 : Matrix I9 I9 (ZMod 2) := fromBlocks Q11 Q12 Q21 Q22

def M9 : Matrix I9 I9 (ZMod 2) := fromBlocks g8 0 0 1

def G9 : Matrix I9 I9 (ZMod 2) := fromBlocks (Omk 8) 0 0 1

def g9 : Matrix I9 I9 (ZMod 2) := P9 * M9 * Q9

lemma P9_gram : P9ᵀ * P9 = G9 := by
  unfold P9 G9
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma P9_Q9 : P9 * Q9 = 1 := by
  unfold P9 Q9
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma Q9_P9 : Q9 * P9 = 1 := by
  unfold P9 Q9
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma M9_G9 : M9ᵀ * G9 * M9 = G9 := by
  unfold M9 G9
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [g8_sympl]

lemma g9_orth : g9ᵀ * g9 = 1 := by
  unfold g9
  calc (P9 * M9 * Q9)ᵀ * (P9 * M9 * Q9) = Q9ᵀ * (M9ᵀ * (P9ᵀ * P9) * M9) * Q9 := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q9ᵀ * G9 * Q9 := by rw [P9_gram, M9_G9]
    _ = (P9 * Q9)ᵀ * (P9 * Q9) := by
          rw [← P9_gram]
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [P9_Q9, transpose_one, Matrix.one_mul]

lemma g9_charpoly : g9.charpoly = f1 * (X - 1) := by
  unfold g9
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, Q9_P9, Matrix.mul_one]
  unfold M9
  rw [charpoly_fromBlocks_zero₁₂, charpoly_g8, charpoly_one, Fintype.card_fin, pow_one]

lemma card_eq (k : ℕ) (hk : 9 ≤ k) : Fintype.card (I9 ⊕ Fin (k - 9)) = Fintype.card (Fin k) := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A reindexing of `Fin k` as `(Fin 8 ⊕ Fin 1) ⊕ Fin (k - 9)`. -/
noncomputable def sig (k : ℕ) (hk : 9 ≤ k) : I9 ⊕ Fin (k - 9) ≃ Fin k :=
  Fintype.equivOfCardEq (card_eq k hk)

/-- The orthogonal element in dimension `k`. -/
noncomputable def gO (k : ℕ) (hk : 9 ≤ k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (fromBlocks g9 0 0 1 : Matrix (I9 ⊕ Fin (k - 9)) (I9 ⊕ Fin (k - 9)) (ZMod 2)).submatrix
    (sig k hk).symm (sig k hk).symm

lemma gO_orth (k : ℕ) (hk : 9 ≤ k) : (gO k hk)ᵀ * gO k hk = 1 := by
  unfold gO
  rw [transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  simp [g9_orth, submatrix_one_equiv]

lemma gO_orth' (k : ℕ) (hk : 9 ≤ k) : (gO k hk)ᵀ * 1 * gO k hk = 1 := by
  rw [Matrix.mul_one, gO_orth]

lemma gO_charpoly (k : ℕ) (hk : 9 ≤ k) :
    (gO k hk).charpoly = (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8) := by
  have : gO k hk = reindex (sig k hk) (sig k hk)
      (fromBlocks g9 0 0 1 : Matrix (I9 ⊕ Fin (k - 9)) (I9 ⊕ Fin (k - 9)) (ZMod 2)) := rfl
  rw [this, charpoly_reindex, charpoly_fromBlocks_zero₁₂, g9_charpoly, charpoly_one,
    Fintype.card_fin, X_sub_one_eq]
  have hk8 : k - 8 = (k - 9) + 1 := by omega
  rw [hk8, pow_succ]
  ring

lemma o_part (k : ℕ) (hk : 9 ≤ k) :
    ∃ g ∈ OGL k, (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
      (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8) :=
  ⟨⟨gO k hk, (gO k hk)ᵀ, mul_eq_one_comm.mp (gO_orth k hk), gO_orth k hk⟩,
    mem_preservingOn _ 1 (midDotForm_eq k) _ (gO_orth' k hk), gO_charpoly k hk⟩

end P2M_dc6584d6

theorem solution :
    cyclotomic 17 (ZMod 2) = (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) *
      (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) ∧
    Irreducible (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
    IsSelfReciprocal (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) ∧
    IsSelfReciprocal (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) ∧
    polyOrder (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) = 17 ∧
    polyOrder (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) = 17 ∧
    (∀ k : ℕ, Even k → 8 ≤ k → ∃ g ∈ SpGL k,
      (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
        (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8)) ∧
    (∀ k : ℕ, 9 ≤ k → ∃ g ∈ OGL k,
      (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
        (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8)) :=
  ⟨P2M_dc6584d6.cyc, P2M_dc6584d6.f1_irr, P2M_dc6584d6.f2_irr, P2M_dc6584d6.f1_rev,
    P2M_dc6584d6.f2_rev,
    P2M_dc6584d6.polyOrder_eq _ P2M_dc6584d6.f1_irr ⟨_, P2M_dc6584d6.cyc⟩,
    P2M_dc6584d6.polyOrder_eq _ P2M_dc6584d6.f2_irr
      ⟨_, by rw [P2M_dc6584d6.cyc, mul_comm]⟩,
    fun k he hk => P2M_dc6584d6.sp_part k he hk, fun k hk => P2M_dc6584d6.o_part k hk⟩
