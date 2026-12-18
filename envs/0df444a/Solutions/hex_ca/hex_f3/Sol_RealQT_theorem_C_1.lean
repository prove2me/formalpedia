-- Prove2me | solution 1 for RealQT.theorem_C_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:29:09.462991+00:00
-- url     : https://prove2.me/submissions/ed9d9677-57b0-4ffa-8dee-e15ae98f30d0

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
import Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7

set_option autoImplicit false

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace A13Aux

/-- `ι(b) = i^b`. -/
noncomputable def iota (b : Fin 2) : ℂ := if b = 1 then Complex.I else 1

/-- `μ(c) = i^{|c|}`. -/
noncomputable def mu {F : Type*} [Fintype F] (c : F → Fin 2) : ℂ := ∏ i, iota (c i)

lemma iota_conj_mul (b : Fin 2) : starRingEnd ℂ (iota b) * iota b = 1 := by
  fin_cases b <;> simp [iota, Complex.conj_I]

lemma I2_eq (a b : Fin 2) : I2 a b = (starRingEnd ℂ (iota a) * iota b).re := by
  fin_cases a <;> fin_cases b <;> simp [I2, iota, Complex.conj_I]

lemma J2_eq (a b : Fin 2) : J2 a b = (Complex.I * (starRingEnd ℂ (iota a) * iota b)).re := by
  fin_cases a <;> fin_cases b <;> simp [J2, iota, Complex.conj_I]

lemma mu_snoc {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    mu x = mu (Fin.init x) * iota (x (Fin.last m)) := by
  unfold mu
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Closed form of `Ī⁽ᴺ⁾` and `J̄⁽ᴺ⁾`. -/
lemma IJbar_closed (N : ℕ) (hN : 1 ≤ N) (x y : Fin N → Fin 2) :
    Ibar N x y = (1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu x) * mu y).re ∧
    Jbar N x y = (1 / 2 : ℝ) ^ (N - 1) * (Complex.I * (starRingEnd ℂ (mu x) * mu y)).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hx : mu x = iota (x 0) := by simp [mu]
    have hy : mu y = iota (y 0) := by simp [mu]
    rw [hx, hy]
    refine ⟨?_, ?_⟩
    · show I2 (x 0) (y 0) = _
      rw [I2_eq]; simp
    · show J2 (x 0) (y 0) = _
      rw [J2_eq]; simp
  | succ m hm ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hI : Ibar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Ibar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
         Jbar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hJ : Jbar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Jbar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
         Ibar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    obtain ⟨ih1, ih2⟩ := ih (Fin.init x) (Fin.init y)
    rw [hI, hJ, ih1, ih2, I2_eq, J2_eq, mu_snoc x, mu_snoc y]
    simp only [Nat.add_sub_cancel]
    set u := starRingEnd ℂ (mu (Fin.init x)) * mu (Fin.init y)
    set v := starRingEnd ℂ (iota (x (Fin.last (m' + 1)))) * iota (y (Fin.last (m' + 1)))
    have e : starRingEnd ℂ (mu (Fin.init x) * iota (x (Fin.last (m' + 1)))) *
        (mu (Fin.init y) * iota (y (Fin.last (m' + 1)))) = u * v := by
      rw [map_mul]; ring
    rw [e]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    constructor <;> ring

/-- The closed form on folds labelled by a linearly ordered set. -/
lemma IJbarOn_closed (F : Type*) [Fintype F] [LinearOrder F] (hF : 1 ≤ Fintype.card F)
    (a a' : F → Fin 2) :
    IbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re ∧
    JbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) *
      (Complex.I * (starRingEnd ℂ (mu a) * mu a')).re := by
  have hmu : ∀ c : F → Fin 2,
      mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
    intro c
    unfold mu
    exact (orderEnum F).prod_comp (fun i => iota (c i))
  have h := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [hmu, hmu] at h
  exact h

end A13Aux

namespace A13Aux

lemma pw_symm_apply (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*) (a : F → Fin 2)
    (x : ∀ i, κ i) :
    (pwEquiv F κ).symm (phaseSplit F κ (a, x)) =
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a, x) := by
  rw [Equiv.symm_apply_eq]
  show phaseSplit F κ (a, x) = phaseSplit F κ
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2)))
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a), x)
  rw [Equiv.apply_symm_apply]

lemma mu_arrow (F : Type*) [Fintype F] [LinearOrder F] (c : F → Fin 2) :
    mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
  unfold mu
  exact (orderEnum F).prod_comp (fun i => iota (c i))

/-- Closed form of `Γ̄` in the party-wise layout. -/
lemma nGammaPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (hF : 1 ≤ Fintype.card F) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (a a' : F → Fin 2)
    (x y : ∀ i, κ i) :
    nGammaPW A (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (A x y * (starRingEnd ℂ (mu a) * mu a')).re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply]
  unfold nGamma
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  obtain ⟨h1, h2⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, h2, mu_arrow, mu_arrow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Closed form of `Ī ⊗ 1` in the party-wise layout. -/
lemma IbarPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (hF : 1 ≤ Fintype.card F) (a a' : F → Fin 2) (x y : ∀ i, κ i) :
    IbarPW F κ (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re *
        (if x = y then 1 else 0) := by
  unfold IbarPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨h1, _⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, mu_arrow, mu_arrow]

lemma prod_sum_univ'' {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, β i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum]
  simp

lemma sum_mu_sq (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] :
    ∑ c : F → Fin 2, mu c * mu c = 0 := by
  have h : ∀ c : F → Fin 2, mu c * mu c = ∏ i, (iota (c i) * iota (c i)) := by
    intro c; unfold mu; rw [← Finset.prod_mul_distrib]
  simp only [h]
  rw [← prod_sum_univ'' (fun (_ : F) (b : Fin 2) => iota b * iota b)]
  have h0 : ∑ b : Fin 2, iota b * iota b = 0 := by
    simp [Fin.sum_univ_two, iota]
  rw [h0]
  obtain ⟨i⟩ := ‹Nonempty F›
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

lemma sum_normSq_mu (F : Type*) [Fintype F] [DecidableEq F] :
    ∑ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 2 ^ Fintype.card F := by
  have h : ∀ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 1 := by
    intro c
    unfold mu
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The key sum: `Σ_c μ(c) · 2^{1-N} Re(z conj(μ c) w) = z w`. -/
lemma key_sum (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (z w : ℂ) :
    ∑ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      z * w := by
  have hre : ∀ u : ℂ, ((u.re : ℝ) : ℂ) = (u + starRingEnd ℂ u) / 2 := by
    intro u; rw [Complex.re_eq_add_conj]
  have hN : 1 ≤ Fintype.card F := Fintype.card_pos
  have expand : ∀ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 *
        (z * w * (starRingEnd ℂ (mu c) * mu c) + starRingEnd ℂ (z * w) * (mu c * mu c)) := by
    intro c
    push_cast
    rw [hre]
    simp only [map_mul, Complex.conj_conj]
    ring
  simp only [expand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_normSq_mu, sum_mu_sq, mul_zero, add_zero]
  have h2r : (1 / 2 : ℝ) ^ (Fintype.card F - 1) / 2 * 2 ^ Fintype.card F = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    calc (1 / 2 : ℝ) ^ k / 2 * (2 ^ k * 2) = (1 / 2 : ℝ) ^ k * 2 ^ k := by ring
      _ = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F = 1 := by
    exact_mod_cast h2r
  calc ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (z * w * 2 ^ Fintype.card F)
      = z * w * (((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F) := by
        ring
    _ = z * w := by rw [h2, mul_one]

end A13Aux

namespace A13Aux

variable {n m : ℕ}

/-- Regrouping the phase coordinates into the blocks of `b`. -/
def bEquiv2 (b : Fin n → Fin m) :
    (Fin n → Fin 2) ≃ (∀ t, ({i // b i = t} → Fin 2)) where
  toFun u t := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext t i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symm2 (b : Fin n → Fin m) (W : ∀ t, ({i // b i = t} → Fin 2)) (t : Fin m) :
    (fun i : {i // b i = t} => (bEquiv2 b).symm W i.1) = W t :=
  congrFun ((bEquiv2 b).apply_symm_apply W) t

lemma mu_blocks (b : Fin n → Fin m) (c : Fin n → Fin 2) :
    mu c = ∏ t, mu (fun i : {i // b i = t} => c i.1) := by
  unfold mu
  exact (Fintype.prod_fiberwise b (fun i => iota (c i))).symm

lemma sum_blocks {R : Type*} [CommSemiring R] (b : Fin n → Fin m)
    (g : ∀ t, ({i // b i = t} → Fin 2) → R) :
    ∑ c : Fin n → Fin 2, ∏ t, g t (fun i : {i // b i = t} => c i.1) =
      ∏ t, ∑ d : {i // b i = t} → Fin 2, g t d := by
  rw [← (bEquiv2 b).symm.sum_comp]
  simp only [restrict_symm2]
  exact (prod_sum_univ'' g).symm

/-- Absorption on the right: `rep(Z) Ī = rep(Z)` in closed form. -/
lemma right_absorb (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (Z : ℂ)
    (a a' : F → Fin 2) :
    ∑ c : F → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card F - 1) *
        (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu a) * mu a')).re := by
  set N := Fintype.card F
  have hterm : ∀ c : F → Fin 2, ((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (1 * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))).re := by
    intro c
    rw [one_mul, show ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu c)) *
          ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, key_sum F 1 (mu a')]
  rw [show (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) * (1 * mu a') =
    (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu a')) by ring,
    Complex.re_ofReal_mul]

/-- The block phase identity, left multiplication: `Ī (⊗_t rep(z_t)) = rep(∏ z_t)`. -/
lemma left_block (b : Fin n → Fin m) (hb : Function.Surjective b) (z : Fin m → ℂ)
    (a c' : Fin n → Fin 2) :
    ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) *
      ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
        (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
          mu (fun i : {i // b i = t} => c' i.1))).re) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
  set Y : ∀ t, ({i // b i = t} → Fin 2) → ℝ := fun t d =>
    (1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
      (z t * (starRingEnd ℂ (mu d) * mu (fun i : {i // b i = t} => c' i.1))).re with hY
  change ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) = _
  have hterm : ∀ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) =
      ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
          ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ))).re := by
    intro c
    have e1 : ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
        ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) := by
      rw [Finset.prod_mul_distrib, ← mu_blocks b c, Complex.ofReal_prod]
    rw [e1, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu a) * mu c) *
          ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum,
    sum_blocks b (fun t d => mu d * ((Y t d : ℝ) : ℂ))]
  have hkey : ∀ t, ∑ d : {i // b i = t} → Fin 2, mu d * ((Y t d : ℝ) : ℂ) =
      z t * mu (fun i : {i // b i = t} => c' i.1) := by
    intro t
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    exact key_sum {i // b i = t} (z t) _
  simp only [hkey]
  rw [Finset.prod_mul_distrib, ← mu_blocks,
    show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
      ((∏ t, z t) * mu c') =
      (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')) by ring,
    Complex.re_ofReal_mul]

end A13Aux

namespace A13Aux

/-- The block phase identity: `Γ̄(⊗_K F_t) = Ī (⊗_K Γ̄(F_t)) Ī` in the party-wise layout. -/
lemma block_identity {n m : ℕ} (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin m) (hb : Function.Surjective b)
    (F : ∀ t, Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ) :
    nGammaPW (blockKron b F) = rprodBlocks b (fun t => nGammaPW (F t)) := by
  unfold rprodBlocks
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i), IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
        (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  set z : Fin m → ℂ := fun t => F t (fun i => x i.1) (fun i => y i.1) with hz
  have hB : ∀ c c' : Fin n → Fin 2,
      blockKron b (fun t => nGammaPW (F t)) (ps (c, x)) (ps (c', y)) =
        ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
          (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
            mu (fun i : {i // b i = t} => c' i.1))).re) := by
    intro c c'
    simp only [blockKron, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    have ht : 1 ≤ Fintype.card {i // b i = t} := Fintype.card_pos
    exact nGammaPW_apply ht (F t) (fun i => c i.1) (fun i => c' i.1) (fun i => x i.1)
      (fun i => y i.1)
  have hL : ∀ c' : Fin n → Fin 2,
      (IbarPW (Fin n) κ * blockKron (κ := fun i => Fin 2 × κ i) b (fun t => nGammaPW (F t)))
        (ps (a, x)) (ps (c', y)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
          ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
    intro c'
    rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
    simp only [hIP, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [hB]
    exact left_block b hb z a c'
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [right_absorb (Fin n) (∏ t, z t) a a', nGammaPW_apply hn']
  rfl

end A13Aux

namespace A13Aux

lemma trace_submatrix_equiv' {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matrix β β R) (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

lemma nGammaPW_psd {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.PosSemidef) : (nGammaPW A).PosSemidef := by
  unfold nGammaPW
  rw [Matrix.reindex_apply]
  exact ((proposition_A_7 _ hF).2.2.2.1 A hA).submatrix _

lemma nGammaPW_trace {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.IsHermitian) :
    (nGammaPW A).trace = 2 * A.trace.re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, trace_submatrix_equiv']
  have h := (proposition_A_7 _ hF).2.2.2.2.2.1 A hA
  rw [h, Complex.ofReal_re]
  ring

lemma blockKron_smul' {n p : ℕ} {κ : Fin n → Type*} {R : Type*} [CommSemiring R]
    (b : Fin n → Fin p) (c : Fin p → R)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b (fun s => c s • M s) = (∏ s, c s) • blockKron b M := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma blockKron_conjTranspose' {n p : ℕ} {κ : Fin n → Type*} (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    (blockKron b M)ᴴ = blockKron b (fun s => (M s)ᴴ) := by
  ext u v
  simp only [Matrix.conjTranspose_apply, blockKron, Matrix.of_apply, star_prod]

lemma card_block_pos {n p : ℕ} (b : Fin n → Fin p) (hb : Function.Surjective b) (s : Fin p) :
    1 ≤ Fintype.card {i // b i = s} := by
  haveI : Nonempty {i // b i = s} := by
    obtain ⟨i, hi⟩ := hb s
    exact ⟨⟨i, hi⟩⟩
  exact Fintype.card_pos

end A13Aux


namespace A13Aux

variable {n p : ℕ}

/-- Regrouping the subsystems into the blocks of `b`. -/
def bEquivG {κ : Fin n → Type*} (b : Fin n → Fin p) : (∀ i, κ i) ≃ (∀ s, BlockSpace κ b s) where
  toFun u s := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext s i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symmG {κ : Fin n → Type*} (b : Fin n → Fin p) (W : ∀ s, BlockSpace κ b s)
    (s : Fin p) : (fun i : {i // b i = s} => (bEquivG b).symm W i.1) = W s :=
  congrFun ((bEquivG b).apply_symm_apply W) s

lemma sum_blocksG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p) (g : ∀ s, BlockSpace κ b s → R) :
    ∑ u : ∀ i, κ i, ∏ s, g s (fun i : {i // b i = s} => u i.1) = ∏ s, ∑ w, g s w := by
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  exact (prod_sum_univ'' g).symm

lemma nGammaPW_apply' {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (hF : 1 ≤ Fintype.card F) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (u v : ∀ i, Fin 2 × κ i) :
    nGammaPW A u v = (1 / 2 : ℝ) ^ (Fintype.card F - 1) *
      (A (fun i => (u i).2) (fun i => (v i).2) *
        (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1))).re :=
  nGammaPW_apply hF A (fun i => (u i).1) (fun i => (v i).1) (fun i => (u i).2) (fun i => (v i).2)

lemma rprod_eq (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    (2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s)) =
      (1 / 2 : ℝ) • nGammaPW (blockKron b σ) := by
  have hp : 1 ≤ p := by
    have := (b ⟨0, hn⟩).isLt
    omega
  unfold rprodBlocks
  rw [blockKron_smul' b (fun _ => (1 / 2 : ℝ)), Matrix.mul_smul, Matrix.smul_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  have hb' := block_identity hn κ b hb σ
  unfold rprodBlocks at hb'
  rw [← hb']
  have hs : (2 : ℝ) ^ (p - 1) * (1 / 2) ^ p = 1 / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hs]

lemma sum_card_blocks (b : Fin n → Fin p) :
    ∑ s, Fintype.card {i // b i = s} = n := by
  have := Fintype.sum_fiberwise b (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin] at this
  exact this

/-- Trace factorization against Kronecker products of real symmetric matrices. -/
lemma kron_trace_factor (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, (σ s).IsHermitian)
    (L : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ) (hL : ∀ s, (L s)ᵀ = L s) :
    ((1 / 2 : ℝ) • nGammaPW (blockKron b σ) * blockKron b L).trace =
      ∏ s, ((1 / 2 : ℝ) • nGammaPW (σ s) * L s).trace := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  -- the block summands
  set h : ∀ s, BlockSpace (fun i => Fin 2 × κ i) b s → BlockSpace (fun i => Fin 2 × κ i) b s → ℂ :=
    fun s u v => σ s (fun i => (u i).2) (fun i => (v i).2) *
      (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1)) * ((L s v u : ℝ) : ℂ)
    with hh
  set T : Fin p → ℂ := fun s => ∑ u, ∑ v, h s u v with hT
  -- each block sum is real
  have hTreal : ∀ s, T s = (((T s).re : ℝ) : ℂ) := by
    intro s
    have hc : starRingEnd ℂ (T s) = T s := by
      simp only [hT, hh, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have h1 : starRingEnd ℂ (σ s (fun i => (v i).2) (fun i => (u i).2)) =
          σ s (fun i => (u i).2) (fun i => (v i).2) := by
        have := congrFun (congrFun (hσ s).eq (fun i => (u i).2)) (fun i => (v i).2)
        rw [Matrix.conjTranspose_apply] at this
        exact this
      have h2 : L s u v = L s v u := by
        have := congrFun (congrFun (hL s) v) u
        rw [Matrix.transpose_apply] at this
        exact this
      rw [h1, h2]
      ring
    exact (Complex.conj_eq_iff_re.mp hc).symm
  -- the block traces
  have hblock : ∀ s, ((1 / 2 : ℝ) • nGammaPW (σ s) * L s).trace =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) * (T s).re := by
    intro s
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [mul_assoc]
    congr 1
    simp only [hT, hh, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [nGammaPW_apply' (card_block_pos b hb s), Complex.re_mul_ofReal]
    ring
  -- the full trace
  have hfull : ((1 / 2 : ℝ) • nGammaPW (blockKron b σ) * blockKron b L).trace =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (∏ s, T s).re := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [mul_assoc]
    congr 1
    have hsum : ∏ s, T s = ∑ u : ∀ i, Fin 2 × κ i, ∑ v : ∀ i, Fin 2 × κ i,
        ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) := by
      have e1 : ∀ u : ∀ i, Fin 2 × κ i, ∑ v : ∀ i, Fin 2 × κ i,
          ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) =
          ∏ s, ∑ w, h s (fun i : {i // b i = s} => u i.1) w := fun u =>
        sum_blocksG (κ := fun i => Fin 2 × κ i) b
          (fun s w => h s (fun i : {i // b i = s} => u i.1) w)
      simp only [e1]
      rw [sum_blocksG (κ := fun i => Fin 2 × κ i) b (fun s w' => ∑ w, h s w' w)]
    rw [hsum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nGammaPW_apply' hn']
    have e2 : ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) =
        (blockKron b σ (fun i => (u i).2) (fun i => (v i).2) *
          (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1))) *
          ((blockKron b L v u : ℝ) : ℂ) := by
      simp only [hh, blockKron, Matrix.of_apply, Finset.prod_mul_distrib, Complex.ofReal_prod]
      rw [mu_blocks b (fun i => (u i).1), mu_blocks b (fun i => (v i).1), map_prod]
    rw [e2, Complex.re_mul_ofReal]
    ring
  rw [hfull]
  simp only [hblock]
  have hprod : ∏ s, T s = ((∏ s, (T s).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun s _ => hTreal s
  rw [hprod, Complex.ofReal_re, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  -- the powers of two
  have hp : p ≤ n := by
    have h1 := sum_card_blocks b
    have : ∑ _s : Fin p, 1 ≤ ∑ s, Fintype.card {i // b i = s} :=
      Finset.sum_le_sum fun s _ => card_block_pos b hb s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hpow : ∏ s, (1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) =
      (1 / 2 : ℝ) ^ (n - p) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h1 := sum_card_blocks b
    have h2 : ∀ s, 1 ≤ Fintype.card {i // b i = s} := card_block_pos b hb
    have h3 : ∑ s, (Fintype.card {i // b i = s} - 1) + ∑ _s : Fin p, 1 = n := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s, (Fintype.card {i // b i = s} - 1 + 1) = ∑ s, Fintype.card {i // b i = s} :=
            Finset.sum_congr rfl fun s _ => Nat.sub_add_cancel (h2 s)
        _ = n := h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
    omega
  rw [hpow]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  calc (1 / 2 : ℝ) * (1 / 2) ^ (n - 1) = (1 / 2) ^ n := by
        rw [← pow_succ']; congr 1; omega
    _ = (1 / 2) ^ p * (1 / 2) ^ (n - p) := by rw [← pow_add]; congr 1; omega

end A13Aux

namespace A13Aux

variable {n p : ℕ}

lemma blockKron_mulG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p)
    (M N : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b M * blockKron b N = blockKron b (fun s => M s * N s) := by
  ext u v
  simp only [Matrix.mul_apply, blockKron, Matrix.of_apply]
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  simp_rw [← Finset.prod_mul_distrib]
  exact (prod_sum_univ'' (fun s j => M s (fun i => u i.1) j * N s j (fun i => v i.1))).symm

lemma blockKron_oneG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p) :
    blockKron b (fun s => (1 : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R)) = 1 := by
  ext u v
  simp only [blockKron, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ (b i)) ?_
    apply Matrix.one_apply_ne
    intro heq
    exact hi (congrFun heq ⟨i, rfl⟩)

lemma trace_blockKronG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M).trace = ∏ s, (M s).trace := by
  simp only [Matrix.trace, Matrix.diag, blockKron, Matrix.of_apply]
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  exact (prod_sum_univ'' (fun s j => M s j j)).symm

open scoped MatrixOrder in
lemma blockKron_psd {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (hσ : ∀ s, (σ s).PosSemidef) : (blockKron b σ).PosSemidef := by
  set B : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ := fun s => CFC.sqrt (σ s) with hBd
  have hB : ∀ s, σ s = (B s)ᴴ * B s := by
    intro s
    have h0 : 0 ≤ σ s := (hσ s).nonneg
    have hS := CFC.sqrt_mul_sqrt_self (σ s) h0
    have hH : (B s)ᴴ = B s := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (σ s))).1
    rw [hH, hS]
  have e : blockKron b σ = (blockKron b B)ᴴ * blockKron b B := by
    rw [blockKron_conjTranspose', blockKron_mulG]
    congr 1
    funext s
    exact hB s
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder in
lemma trace_mul_nonneg_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [hSh] at this
  exact this.trace_nonneg

lemma symm_of_psd {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef) : Gᵀ = G := by
  have h := hG.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

end A13Aux


namespace A13Aux

variable {n p m : ℕ}

/-- Absorption on the left, in closed form. -/
lemma left_absorb (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (Z : ℂ)
    (a a' : F → Fin 2) :
    ∑ c : F → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu c).re) *
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu a) * mu a')).re := by
  set N := Fintype.card F
  have hterm : ∀ c : F → Fin 2, ((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu a) * mu c).re) *
      ((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re) =
      ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))).re := by
    intro c
    rw [show ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu a) * mu c) *
          ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, key_sum F Z (mu a')]
  rw [show (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) * (Z * mu a') =
    (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu a')) by ring,
    Complex.re_ofReal_mul]

/-- `Ī Γ̄{A} Ī = Γ̄{A}` in the party-wise layout. -/
lemma absorb (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    IbarPW (Fin n) κ * nGammaPW A * IbarPW (Fin n) κ = nGammaPW A := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i),
      IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
          (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  have hG : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i), nGammaPW A (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (A x1 y1 * (starRingEnd ℂ (mu c) * mu c')).re :=
    fun c c' x1 y1 => nGammaPW_apply hn' A c c' x1 y1
  have hL : ∀ c' : Fin n → Fin 2, (IbarPW (Fin n) κ * nGammaPW A) (ps (a, x)) (ps (c', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (A x y * (starRingEnd ℂ (mu a) * mu c')).re := by
    intro c'
    rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
    simp only [hIP, hG, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact left_absorb (Fin n) (A x y) a c'
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [right_absorb (Fin n) (A x y) a a', hG]

lemma nGamma_sum (N : ℕ) (hN : 1 ≤ N) {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (F : α → Matrix ι ι ℂ) : ∑ x, nGamma N (F x) = nGamma N (∑ x, F x) := by
  have hadd : ∀ A B : Matrix ι ι ℂ, nGamma N (A + B) = nGamma N A + nGamma N B := by
    intro A B
    have := (proposition_A_7 N hN).1 A B 1 1
    simpa using this
  have hzero : nGamma N (0 : Matrix ι ι ℂ) = 0 := by
    have := (proposition_A_7 N hN).1 (0 : Matrix ι ι ℂ) 0 0 0
    simpa using this
  let φ : Matrix ι ι ℂ →+ Matrix ((Fin N → Fin 2) × ι) ((Fin N → Fin 2) × ι) ℝ :=
    { toFun := nGamma N, map_zero' := hzero, map_add' := hadd }
  exact (map_sum φ F Finset.univ).symm

lemma blockKron_herm' (b : Fin n → Fin p) {κ : Fin n → Type*}
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hM : ∀ s, (M s).IsHermitian) :
    (blockKron b M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [blockKron_conjTranspose']
  congr 1
  funext s
  exact (hM s).eq

/-- Statistics of QT states and Hermitian block observables in the real picture. -/
lemma trace_stat (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : IsDensity ρ) (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (hM : M.IsHermitian) :
    (ρ * M).trace.re = ((1 / 2 : ℝ) • nGammaPW ρ * nGammaPW M).trace := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have h7 := (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.2.2.2.2 ρ M hρ.1.1 hM
  have hT : (nGamma (Fintype.card (Fin n)) ρ)ᵀ = nGamma (Fintype.card (Fin n)) ρ := by
    rw [← (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.1 ρ, hρ.1.1.eq]
  rw [hρ.1.1.eq, hT] at h7
  rw [h7, Complex.ofReal_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  unfold nGammaPW
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv']
  ring

/-- The real image of a product of QT source states: a state, operationally independent,
with factorizing statistics. -/
lemma image_product (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, IsDensity (σ s)) :
    IsDensity ((1 / 2 : ℝ) • nGammaPW (blockKron b σ)) ∧
      IsOpIndep b ((1 / 2 : ℝ) • nGammaPW (blockKron b σ)) := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have hfac := kron_trace_factor hn κ b hb σ (fun s => (hσ s).1.1)
  have hloc : ∀ s, ((1 / 2 : ℝ) • nGammaPW (σ s)).trace = 1 := by
    intro s
    have h : (nGammaPW (σ s)).trace = 2 * (σ s).trace.re :=
      nGammaPW_trace (card_block_pos b hb s) (σ s) (hσ s).1.1
    rw [Matrix.trace_smul, smul_eq_mul, h, (hσ s).2, Complex.one_re]
    norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (nGammaPW_psd hn' _ (blockKron_psd b σ fun s => (hσ s).1)).smul (by norm_num)
  · have hH : (blockKron b σ).IsHermitian := blockKron_herm' b σ fun s => (hσ s).1.1
    have h := nGammaPW_trace hn' (blockKron b σ) hH
    rw [Matrix.trace_smul, smul_eq_mul, h, trace_blockKronG,
      Finset.prod_eq_one (fun s _ => (hσ s).2), Complex.one_re]
    norm_num
  · intro Xs As _ F hF
    refine ⟨fun s x a => ((1 / 2 : ℝ) • nGammaPW (σ s) * F s x a).trace, fun s x a => ?_,
      fun s x => ?_, fun x a => ?_⟩
    · exact trace_mul_nonneg_real
        ((nGammaPW_psd (card_block_pos b hb s) _ (hσ s).1).smul (by norm_num)) ((hF s x).1 a)
    · rw [← Matrix.trace_sum, ← Matrix.mul_sum, (hF s x).2, Matrix.mul_one]
      exact hloc s
    · rw [RCLike.re_to_real]
      exact hfac _ (fun s => symm_of_psd ((hF s (x s)).1 (a s)))

end A13Aux

namespace A13Aux

lemma sum_agree_off {F : Type*} [Fintype F] [DecidableEq F] (j : F) (c : F → Fin 2)
    (f : (F → Fin 2) → ℂ) :
    ∑ c' : F → Fin 2, (if ∀ i, i ≠ j → c' i = c i then f c' else 0) =
      ∑ b : Fin 2, f (Function.update c j b) := by
  have h1 : ∀ b : Fin 2, f (Function.update c j b) =
      ∑ c' : F → Fin 2, if c' = Function.update c j b then f c' else 0 := by
    intro b
    rw [Finset.sum_ite_eq']
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : ∀ i, i ≠ j → c' i = c i
  · rw [if_pos h, Finset.sum_eq_single (c' j)]
    · rw [if_pos]
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h i hi
    · intro b _ hb
      rw [if_neg]
      intro hc
      apply hb
      have := congrFun hc j
      simpa using this.symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [if_neg]
    intro hc
    apply h
    intro i hi
    rw [hc, Function.update_of_ne hi]

lemma mu_conj_update {F : Type*} [Fintype F] [DecidableEq F] (j : F) (c : F → Fin 2)
    (b : Fin 2) :
    starRingEnd ℂ (mu c) * mu (Function.update c j b) =
      starRingEnd ℂ (iota (c j)) * iota b := by
  unfold mu
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => iota (Function.update c j b i)) (Finset.mem_univ j)]
  simp only [Function.update_self]
  have h : ∏ x ∈ Finset.univ.erase j, iota (Function.update c j b x) =
      ∏ x ∈ Finset.univ.erase j, iota (c x) :=
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h, map_mul, map_prod]
  have h2 : (∏ x ∈ Finset.univ.erase j, starRingEnd ℂ (iota (c x))) *
      ∏ x ∈ Finset.univ.erase j, iota (c x) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)
  calc starRingEnd ℂ (iota (c j)) * (∏ x ∈ Finset.univ.erase j, starRingEnd ℂ (iota (c x))) *
        (iota b * ∏ x ∈ Finset.univ.erase j, iota (c x))
      = starRingEnd ℂ (iota (c j)) * iota b * ((∏ x ∈ Finset.univ.erase j,
          starRingEnd ℂ (iota (c x))) * ∏ x ∈ Finset.univ.erase j, iota (c x)) := by ring
    _ = starRingEnd ℂ (iota (c j)) * iota b := by rw [h2, mul_one]

lemma inner_two (z : ℂ) (b : Fin 2) :
    ∑ b' : Fin 2, starRingEnd ℂ (iota b) * iota b' *
      (((z * (starRingEnd ℂ (iota b') * iota b)).re : ℝ) : ℂ) = z := by
  apply Complex.ext <;> fin_cases b <;>
    simp [Fin.sum_univ_two, iota, Complex.conj_I, Complex.mul_re, Complex.mul_im]


end A13Aux

namespace C1Aux

open A13Aux

/-- The relocalised real map of a complex map `E`, at the party `j`. -/
noncomputable def realMap {F : Type*} [Fintype F] [DecidableEq F] {κin κout : F → Type*}
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] (j : F)
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (X : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ :=
  Matrix.of fun U V => (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ a' : Fin 2, ∑ x : ∀ i, κin i, ∑ y : ∀ i, κin i,
    X (fun i => (if i = j then a else (U i).1, x i)) (fun i => (if i = j then a' else (V i).1, y i)) *
      (E (Matrix.single x y 1) (fun i => (U i).2) (fun i => (V i).2) *
        (starRingEnd ℂ (iota (U j).1) * iota a * (starRingEnd ℂ (iota a') * iota (V j).1))).re

lemma idx_eq_iff {F : Type*} [DecidableEq F] {κin κout : F → Type*} (j : F) (a : Fin 2)
    (x : ∀ i, κin i) (W : ∀ i, Fin 2 × κout i) (w : ∀ i, Fin 2 × κin i) :
    (w = fun i => (if i = j then a else (W i).1, x i)) ↔
      (a = (w j).1 ∧ x = (fun i => (w i).2) ∧ ∀ i, i ≠ j → (w i).1 = (W i).1) := by
  constructor
  · intro h
    subst h
    refine ⟨by simp, rfl, fun i hi => by simp [hi]⟩
  · rintro ⟨rfl, rfl, h3⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp only [if_neg hi]
      rw [← h3 i hi]

lemma realMap_single {F : Type*} [Fintype F] [DecidableEq F] {κin κout : F → Type*}
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)] (j : F)
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (u v : ∀ i, Fin 2 × κin i) (U V : ∀ i, Fin 2 × κout i) :
    realMap j E (Matrix.single u v 1) U V =
      (1 / 2 : ℝ) * (if (∀ i, i ≠ j → (u i).1 = (U i).1) ∧ (∀ i, i ≠ j → (v i).1 = (V i).1) then
        (E (Matrix.single (fun i => (u i).2) (fun i => (v i).2) 1) (fun i => (U i).2) (fun i => (V i).2) *
          (starRingEnd ℂ (iota (U j).1) * iota (u j).1 *
            (starRingEnd ℂ (iota (v j).1) * iota (V j).1))).re else 0) := by
  classical
  unfold realMap
  rw [Matrix.of_apply]
  congr 1
  set C := (∀ i, i ≠ j → (u i).1 = (U i).1) ∧ (∀ i, i ≠ j → (v i).1 = (V i).1) with hC
  have key : ∀ (a a' : Fin 2) (x y : ∀ i, κin i),
      Matrix.single u v (1 : ℝ) (fun i => (if i = j then a else (U i).1, x i))
        (fun i => (if i = j then a' else (V i).1, y i)) =
      (if a = (u j).1 then 1 else 0) * ((if a' = (v j).1 then 1 else 0) *
        ((if x = (fun i => (u i).2) then 1 else 0) * ((if y = (fun i => (v i).2) then 1 else 0) *
          (if C then 1 else 0)))) := by
    intro a a' x y
    rw [Matrix.single_apply]
    by_cases h1 : u = fun i => (if i = j then a else (U i).1, x i)
    · by_cases h2 : v = fun i => (if i = j then a' else (V i).1, y i)
      · rw [if_pos ⟨h1, h2⟩]
        obtain ⟨e1, e2, e3⟩ := (idx_eq_iff j a x U u).mp h1
        obtain ⟨f1, f2, f3⟩ := (idx_eq_iff j a' y V v).mp h2
        rw [if_pos e1, if_pos f1, if_pos e2, if_pos f2, if_pos ⟨e3, f3⟩]
        ring
      · rw [if_neg (fun h => h2 h.2)]
        by_cases ha' : a' = (v j).1
        · by_cases hy : y = (fun i => (v i).2)
          · by_cases hc : C
            · exfalso; exact h2 ((idx_eq_iff j a' y V v).mpr ⟨ha', hy, hc.2⟩)
            · rw [if_neg hc]; ring
          · rw [if_neg hy]; ring
        · rw [if_neg ha']; ring
    · rw [if_neg (fun h => h1 h.1)]
      by_cases ha : a = (u j).1
      · by_cases hx : x = (fun i => (u i).2)
        · by_cases hc : C
          · exfalso; exact h1 ((idx_eq_iff j a x U u).mpr ⟨ha, hx, hc.1⟩)
          · rw [if_neg hc]; ring
        · rw [if_neg hx]; ring
      · rw [if_neg ha]; ring
  simp only [key]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (u j).1 (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single (v j).1 (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single (fun i => (u i).2) (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single (fun i => (v i).2) (fun a _ ha => by simp [ha]) (by simp)]
  rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]

end C1Aux

namespace C1Aux

open A13Aux

lemma mu_split {F : Type*} [Fintype F] [DecidableEq F] (j : F) (W : F → Fin 2) :
    mu W = iota (W j) * ∏ i ∈ Finset.univ.erase j, iota (W i) := by
  unfold mu
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

lemma mu_update' {F : Type*} [Fintype F] [DecidableEq F] (j : F) (W : F → Fin 2) (t : Fin 2) :
    mu (Function.update W j t) = iota t * ∏ i ∈ Finset.univ.erase j, iota (W i) := by
  rw [mu_split j]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The phase sum of one block of the relocalised map. -/
lemma block_phase_sum {F : Type*} [Fintype F] [DecidableEq F] (j : F) (W W' : F → Fin 2) (e : ℂ) :
    ∑ d : F → Fin 2, ∑ d' : F → Fin 2, starRingEnd ℂ (mu d) * mu d' *
      ((((1 / 2 : ℝ) * (if (∀ i, i ≠ j → d i = W i) ∧ (∀ i, i ≠ j → d' i = W' i) then
        (e * (starRingEnd ℂ (iota (W j)) * iota (d j) *
          (starRingEnd ℂ (iota (d' j)) * iota (W' j)))).re else 0)) : ℝ) : ℂ) =
      e * (starRingEnd ℂ (mu W) * mu W') := by
  classical
  set g : (F → Fin 2) → (F → Fin 2) → ℂ := fun d d' => starRingEnd ℂ (mu d) * mu d' *
    ((((1 / 2 : ℝ) * (e * (starRingEnd ℂ (iota (W j)) * iota (d j) *
      (starRingEnd ℂ (iota (d' j)) * iota (W' j)))).re) : ℝ) : ℂ) with hg
  have hrow : ∀ d : F → Fin 2, (∑ d' : F → Fin 2, starRingEnd ℂ (mu d) * mu d' *
      ((((1 / 2 : ℝ) * (if (∀ i, i ≠ j → d i = W i) ∧ (∀ i, i ≠ j → d' i = W' i) then
        (e * (starRingEnd ℂ (iota (W j)) * iota (d j) *
          (starRingEnd ℂ (iota (d' j)) * iota (W' j)))).re else 0)) : ℝ) : ℂ)) =
      if (∀ i, i ≠ j → d i = W i) then ∑ t' : Fin 2, g d (Function.update W' j t') else 0 := by
    intro d
    by_cases h1 : ∀ i, i ≠ j → d i = W i
    · rw [if_pos h1, ← sum_agree_off j W' (g d)]
      refine Finset.sum_congr rfl fun d' _ => ?_
      by_cases h2 : ∀ i, i ≠ j → d' i = W' i
      · rw [if_pos ⟨h1, h2⟩, if_pos h2]
      · rw [if_neg (fun h => h2 h.2), if_neg h2]; simp
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun d' _ => ?_
      rw [if_neg (fun h => h1 h.1)]; simp
  simp only [hrow]
  rw [sum_agree_off j W (fun d => ∑ t' : Fin 2, g d (Function.update W' j t'))]
  simp only [hg, Function.update_self]
  simp only [mu_update']
  set P := ∏ i ∈ Finset.univ.erase j, iota (W i) with hP
  set P' := ∏ i ∈ Finset.univ.erase j, iota (W' i) with hP'
  set z := e * (starRingEnd ℂ (iota (W j)) * iota (W' j)) with hz
  have hre : ∀ t t' : Fin 2, (e * (starRingEnd ℂ (iota (W j)) * iota t *
      (starRingEnd ℂ (iota t') * iota (W' j)))).re = (z * (starRingEnd ℂ (iota t') * iota t)).re := by
    intro t t'
    congr 1
    rw [hz]; ring
  simp only [hre]
  have h2 : ∀ t : Fin 2, ∑ t' : Fin 2, starRingEnd ℂ (iota t * P) * (iota t' * P') *
      ((((1 / 2 : ℝ) * (z * (starRingEnd ℂ (iota t') * iota t)).re) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (starRingEnd ℂ P * P') * z := by
    intro t
    have := inner_two z t
    calc ∑ t' : Fin 2, starRingEnd ℂ (iota t * P) * (iota t' * P') *
          ((((1 / 2 : ℝ) * (z * (starRingEnd ℂ (iota t') * iota t)).re) : ℝ) : ℂ)
        = (1 / 2 : ℂ) * (starRingEnd ℂ P * P') * ∑ t' : Fin 2, starRingEnd ℂ (iota t) * iota t' *
            (((z * (starRingEnd ℂ (iota t') * iota t)).re : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [map_mul]
          push_cast
          ring
      _ = (1 / 2 : ℂ) * (starRingEnd ℂ P * P') * z := by rw [this]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mu_split j W, mu_split j W', ← hP, ← hP', hz, map_mul]
  push_cast
  ring

end C1Aux

namespace C1Aux

open A13Aux

variable {n p : ℕ}

/-- The relocalised block maps simulate the complex block maps on standard images. -/
lemma sim (hn : 1 ≤ n) {κ κ' : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] (b : Fin n → Fin p)
    (js : ∀ α, {i : Fin n // b i = α})
    (E : ∀ α, Matrix (BlockSpace κ b α) (BlockSpace κ b α) ℂ →
      Matrix (BlockSpace κ' b α) (BlockSpace κ' b α) ℂ)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    blockMap (κ := fun i => Fin 2 × κ i) (κ' := fun i => Fin 2 × κ' i) b
      (fun α => realMap (js α) (E α)) (nGammaPW ρ) = nGammaPW (blockMap b E ρ) := by
  classical
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  ext U V
  rw [nGammaPW_apply' hn' (blockMap b E ρ) U V]
  set ps := phaseSplit (Fin n) κ with hps
  set W : ∀ α, {i : Fin n // b i = α} → Fin 2 := fun α i => (U i.1).1 with hW
  set W' : ∀ α, {i : Fin n // b i = α} → Fin 2 := fun α i => (V i.1).1 with hW'
  set e : (∀ i, κ i) → (∀ i, κ i) → Fin p → ℂ := fun x y α =>
    E α (Matrix.single (fun i => x i.1) (fun i => y i.1) 1) (fun i => (U i.1).2) (fun i => (V i.1).2)
    with he
  set T : (∀ i, κ i) → (∀ i, κ i) → ∀ α, ({i : Fin n // b i = α} → Fin 2) →
      ({i : Fin n // b i = α} → Fin 2) → ℝ := fun x y α d d' =>
    (1 / 2 : ℝ) * (if (∀ i, i ≠ js α → d i = W α i) ∧ (∀ i, i ≠ js α → d' i = W' α i) then
      (e x y α * (starRingEnd ℂ (iota (W α (js α))) * iota (d (js α)) *
        (starRingEnd ℂ (iota (d' (js α))) * iota (W' α (js α))))).re else 0) with hT
  have hentry : ∀ (c c' : Fin n → Fin 2) (x y : ∀ i, κ i),
      blockKron (κ := fun i => Fin 2 × κ' i) b
        (fun α => realMap (js α) (E α) (Matrix.single (fun i => (ps (c, x)) i.1)
          (fun i => (ps (c', y)) i.1) 1)) U V =
      ∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) := by
    intro c c' x y
    simp only [blockKron, Matrix.of_apply]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [realMap_single]
    rfl
  have hG : ∀ (c c' : Fin n → Fin 2) (x y : ∀ i, κ i), nGammaPW ρ (ps (c, x)) (ps (c', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu c) * mu c')).re :=
    fun c c' x y => nGammaPW_apply hn' ρ c c' x y
  have hphase : ∀ x y : ∀ i, κ i, ∑ c : Fin n → Fin 2, ∑ c' : Fin n → Fin 2,
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu c) * mu c')).re *
        ∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (ρ x y * (∏ α, e x y α) * (starRingEnd ℂ (mu (fun i => (U i).1)) * mu (fun i => (V i).1))).re := by
    intro x y
    have hterm : ∀ c c' : Fin n → Fin 2,
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu c) * mu c')).re *
          ∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) =
        ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
          ∏ α, (starRingEnd ℂ (mu (fun i : {i // b i = α} => c i.1)) *
            mu (fun i : {i // b i = α} => c' i.1) *
              ((T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ))).re := by
      intro c c'
      have e1 : ∏ α, (starRingEnd ℂ (mu (fun i : {i // b i = α} => c i.1)) *
            mu (fun i : {i // b i = α} => c' i.1) *
              ((T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ)) =
          starRingEnd ℂ (mu c) * mu c' *
            ((∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, ← mu_blocks b c,
          ← mu_blocks b c', ← Complex.ofReal_prod]
      rw [e1, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
          (starRingEnd ℂ (mu c) * mu c' *
            ((∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ)) =
          (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
            (ρ x y * (starRingEnd ℂ (mu c) * mu c')) *
              ((∏ α, T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    simp only [hterm]
    simp only [← Complex.re_sum, ← Finset.mul_sum]
    have hinner : ∀ c : Fin n → Fin 2, ∑ c' : Fin n → Fin 2,
        ∏ α, (starRingEnd ℂ (mu (fun i : {i // b i = α} => c i.1)) *
          mu (fun i : {i // b i = α} => c' i.1) *
            ((T x y α (fun i => c i.1) (fun i => c' i.1) : ℝ) : ℂ)) =
        ∏ α, ∑ d' : {i // b i = α} → Fin 2,
          (starRingEnd ℂ (mu (fun i : {i // b i = α} => c i.1)) * mu d' *
            ((T x y α (fun i => c i.1) d' : ℝ) : ℂ)) := fun c =>
      sum_blocks b (fun α d' => starRingEnd ℂ (mu (fun i : {i // b i = α} => c i.1)) * mu d' *
        ((T x y α (fun i => c i.1) d' : ℝ) : ℂ))
    simp only [hinner]
    rw [sum_blocks b (fun α d => ∑ d' : {i // b i = α} → Fin 2,
      (starRingEnd ℂ (mu d) * mu d' * ((T x y α d d' : ℝ) : ℂ)))]
    have hblock : ∀ α, ∑ d : {i // b i = α} → Fin 2, ∑ d' : {i // b i = α} → Fin 2,
        starRingEnd ℂ (mu d) * mu d' * ((T x y α d d' : ℝ) : ℂ) =
        e x y α * (starRingEnd ℂ (mu (W α)) * mu (W' α)) := by
      intro α
      exact block_phase_sum (js α) (W α) (W' α) (e x y α)
    simp only [hblock]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod]
    have hmu1 : ∏ α, mu (W α) = mu (fun i => (U i).1) := (mu_blocks b (fun i => (U i).1)).symm
    have hmu2 : ∏ α, mu (W' α) = mu (fun i => (V i).1) := (mu_blocks b (fun i => (V i).1)).symm
    rw [hmu1, hmu2]
    rw [show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
        ((∏ α, e x y α) * (starRingEnd ℂ (mu (fun i => (U i).1)) * mu (fun i => (V i).1))) =
        (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
          (ρ x y * (∏ α, e x y α) * (starRingEnd ℂ (mu (fun i => (U i).1)) *
            mu (fun i => (V i).1))) by ring, Complex.re_ofReal_mul]
  -- assemble
  have sum_ps : ∀ f : (∀ i, Fin 2 × κ i) → ℝ, ∑ u, f u = ∑ c, ∑ x, f (ps (c, x)) := by
    intro f
    rw [← ps.sum_comp, Fintype.sum_prod_type]
  unfold blockMap
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_ps]
  simp only [sum_ps (fun v => nGammaPW ρ _ v * _), hG, hentry]
  have reorder : ∀ g : (Fin n → Fin 2) → (∀ i, κ i) → (Fin n → Fin 2) → (∀ i, κ i) → ℝ,
      ∑ c, ∑ x, ∑ c', ∑ y, g c x c' y = ∑ x, ∑ y, ∑ c, ∑ c', g c x c' y := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ c, ∑ c', ∑ y, g c x c' y = ∑ c, ∑ y, ∑ c', g c x c' y :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ y, ∑ c, ∑ c', g c x c' y := Finset.sum_comm
  rw [reorder]
  simp only [hphase]
  simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  rfl

end C1Aux

namespace C1Aux

open A13Aux

variable {n p : ℕ}

lemma mu_conj_mul' {F : Type*} [Fintype F] (c : F → Fin 2) : starRingEnd ℂ (mu c) * mu c = 1 := by
  unfold mu
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)

lemma trace_nGammaPW (hn : 1 ≤ n) {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) : (nGammaPW A).trace = 2 * A.trace.re := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  unfold Matrix.trace Matrix.diag
  rw [← (phaseSplit (Fin n) κ).sum_comp, Fintype.sum_prod_type]
  simp only [nGammaPW_apply hn', mu_conj_mul', mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  push_cast
  have : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ k = 2 := by
    rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  calc (2 : ℝ) ^ (k + 1) * ((1 / 2) ^ k * (A x x).re) = ((2 : ℝ) ^ (k + 1) * (1 / 2) ^ k) * (A x x).re := by ring
    _ = 2 * (A x x).re := by rw [this]

lemma blockMap_smul {R : Type*} [CommRing R] {κ κ' : Fin n → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p)
    (E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R →
      Matrix (BlockSpace κ' b s) (BlockSpace κ' b s) R) (c : R) (X : Matrix (∀ i, κ i) (∀ i, κ i) R) :
    blockMap b E (c • X) = c • blockMap b E X := by
  unfold blockMap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_smul, smul_eq_mul]

/-- `blockMap` of conjugations is conjugation by the block Kronecker product. -/
lemma blockMap_conj {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (N : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (X : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    blockMap b (fun s => fun Y => N s * Y * (N s)ᴴ) X = blockKron b N * X * (blockKron b N)ᴴ := by
  classical
  ext u v
  unfold blockMap
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp only [blockKron, Matrix.of_apply]
  have hpt : ∀ (s : Fin p) (x y : BlockSpace κ b s) (u' v' : BlockSpace κ b s),
      ((N s * Matrix.single x y (1 : ℂ) * (N s)ᴴ : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ))
        u' v' = N s u' x * star (N s v' y) := by
    intro s x y u' v'
    have h1 : ∀ c, (N s * Matrix.single x y (1 : ℂ)) u' c = if y = c then N s u' x else 0 := by
      intro c
      rw [Matrix.mul_apply]
      simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hc : y = c
      · simp [hc]
      · simp [hc]
    rw [Matrix.mul_apply]
    simp only [h1, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  simp only [hpt, Finset.prod_mul_distrib]
  simp only [Complex.star_def, ← map_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end C1Aux

namespace C1Aux

open A13Aux

/-- The initial embedding. -/
noncomputable def Φ0f : (n : ℕ) → (κ : Fin n → Type) → Matrix (∀ i, κ i) (∀ i, κ i) ℂ →
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  fun _ _ ρ => (1 / 2 : ℝ) • nGammaPW ρ

/-- The relocalised channels. -/
noncomputable def ΦEf : ChannelMapFamily := by
  classical
  exact fun F κin κout E =>
    if h : Nonempty F ∧ Finite F ∧ (∀ i, Finite (κin i)) then
      (haveI := h.2.1
       haveI := h.2.2
       letI : Fintype F := Fintype.ofFinite F
       letI : ∀ i, Fintype (κin i) := fun i => Fintype.ofFinite (κin i)
       realMap (Classical.choice h.1) E)
    else fun _ => 0

/-- The relocalised subchannels. -/
noncomputable def ΦMf : SubchannelMapFamily := fun F κ M => ΦEf F κ κ M

lemma realMap_inst {F : Type} {κin κout : F → Type} (i1 i2 : Fintype F) (d1 d2 : DecidableEq F)
    (f1 f2 : ∀ i, Fintype (κin i)) (e1 e2 : ∀ i, DecidableEq (κin i)) (j : F)
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ) :
    @realMap F i1 d1 κin κout f1 e1 j E = @realMap F i2 d2 κin κout f2 e2 j E := by
  obtain rfl := Subsingleton.elim i1 i2
  obtain rfl := Subsingleton.elim d1 d2
  obtain rfl := Subsingleton.elim f1 f2
  obtain rfl := Subsingleton.elim e1 e2
  rfl

lemma ΦEf_eq {F : Type} [Fintype F] [DecidableEq F] [hne : Nonempty F] {κin κout : F → Type}
    [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ) :
    ΦEf F κin κout E = realMap (Classical.choice hne) E := by
  have h : Nonempty F ∧ Finite F ∧ (∀ i, Finite (κin i)) :=
    ⟨hne, Finite.of_fintype F, fun i => Finite.of_fintype (κin i)⟩
  unfold ΦEf
  rw [dif_pos h]
  exact realMap_inst _ _ _ _ _ _ _ _ _ _

end C1Aux

namespace C1Aux

open A13Aux

variable {n : ℕ}

lemma main_ind (hn : 1 ≤ n) : ∀ {S : Spaces n} {T : ℕ} (P : AdaptiveProtocol n S T)
    (r : P.Prefix), P.IsQT → ∀ ρ : Matrix (∀ i, S.sp i) (∀ i, S.sp i) ℂ,
      P.rqtProb ΦEf ΦMf ((1 / 2 : ℝ) • nGammaPW ρ) r = P.qtProb ρ r := by
  intro S T P r
  induction r with
  | here P =>
    intro _ ρ
    simp only [AdaptiveProtocol.rqtProb, AdaptiveProtocol.qtProb]
    rw [Matrix.trace_smul, trace_nGammaPW hn, smul_eq_mul]
    ring
  | @step S T S' p lam E q mu X _ N next x r ih =>
    intro hQT ρ
    simp only [AdaptiveProtocol.IsQT] at hQT
    obtain ⟨hlam, hmu, _, _, hnext⟩ := hQT
    simp only [AdaptiveProtocol.rqtProb, AdaptiveProtocol.qtProb]
    have hne1 : ∀ α, Nonempty {i : Fin n // lam i = α} := fun α => by
      obtain ⟨i, hi⟩ := hlam α
      exact ⟨⟨i, hi⟩⟩
    have hne2 : ∀ β, Nonempty {i : Fin n // mu i = β} := fun β => by
      obtain ⟨i, hi⟩ := hmu β
      exact ⟨⟨i, hi⟩⟩
    have e1 : (fun α => ΦEf {i // lam i = α} (fun i => S.sp i.1) (fun i => S'.sp i.1) (E α)) =
        fun α => realMap (Classical.choice (hne1 α)) (E α) := by
      funext α
      haveI := hne1 α
      exact ΦEf_eq (E α)
    have e2 : (fun β => ΦMf {i // mu i = β} (fun i => S'.sp i.1)
        (fun Y => N β (x β) * Y * (N β (x β))ᴴ)) =
        fun β => realMap (Classical.choice (hne2 β)) (fun Y => N β (x β) * Y * (N β (x β))ᴴ) := by
      funext β
      haveI := hne2 β
      exact ΦEf_eq _
    rw [e1, e2, blockMap_smul, sim hn, blockMap_smul, sim hn, blockMap_conj]
    exact ih (hnext x) _

end C1Aux

namespace C1Aux

open A13Aux

variable {F : Type*} [Fintype F] [DecidableEq F] {κin κout : F → Type*}
  [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]

/-- Sum over the input indices agreeing with `U` off the party `j`. -/
lemma sum_off {κo : F → Type*} (j : F) (U : ∀ i, Fin 2 × κo i) (f : (∀ i, Fin 2 × κin i) → ℝ) :
    ∑ u : ∀ i, Fin 2 × κin i, (if ∀ i, i ≠ j → (u i).1 = (U i).1 then f u else 0) =
      ∑ a : Fin 2, ∑ x : ∀ i, κin i, f (fun i => (if i = j then a else (U i).1, x i)) := by
  rw [← (phaseSplit F κin).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (c : F → Fin 2) (x : ∀ i, κin i),
      (if ∀ i, i ≠ j → (phaseSplit F κin (c, x) i).1 = (U i).1 then f (phaseSplit F κin (c, x)) else 0) =
      (if ∀ i, i ≠ j → c i = (fun i => (U i).1) i then f (phaseSplit F κin (c, x)) else 0) := by
    intro c x; rfl
  simp only [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 := sum_agree_off j (fun i => (U i).1) (fun c => ((f (phaseSplit F κin (c, x)) : ℝ) : ℂ))
  have h3 : ∀ c : F → Fin 2, ((if ∀ i, i ≠ j → c i = (fun i => (U i).1) i then
      f (phaseSplit F κin (c, x)) else 0 : ℝ) : ℂ) =
      if ∀ i, i ≠ j → c i = (fun i => (U i).1) i then ((f (phaseSplit F κin (c, x)) : ℝ) : ℂ) else 0 := by
    intro c; split_ifs <;> simp
  apply Complex.ofReal_injective
  push_cast
  simp only [h3]
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  funext i
  simp only [phaseSplit, Equiv.coe_fn_mk]
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi, hi]

/-- The real representation of a complex operator, relocalised at `j`. -/
noncomputable def rep {κo : F → Type*} (j : F) (A : Matrix (∀ i, κo i) (∀ i, κin i) ℂ) :
    Matrix (∀ i, Fin 2 × κo i) (∀ i, Fin 2 × κin i) ℝ :=
  Matrix.of fun U u => if ∀ i, i ≠ j → (u i).1 = (U i).1 then
    (A (fun i => (U i).2) (fun i => (u i).2) * (starRingEnd ℂ (iota (U j).1) * iota (u j).1)).re else 0

lemma two_sum_re (p q : ℂ) : ∑ σ : Fin 2, (iota σ * p).re * (iota σ * q).re =
    (p * starRingEnd ℂ q).re := by
  rw [Fin.sum_univ_two]
  simp [iota, Complex.mul_re]

lemma mulXT {α β : Type*} [Fintype β] (R : Matrix α β ℝ) (X : Matrix β β ℝ) (U V : α) :
    (R * X * Rᵀ) U V = ∑ u, ∑ v, R U u * X u v * R V v := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- One Kraus operator: the relocalised map of a conjugation is a real Kraus map. -/
lemma realMap_conj {κo : F → Type*} (j : F) (A : Matrix (∀ i, κo i) (∀ i, κin i) ℂ)
    (X : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    realMap j (fun Y => A * Y * Aᴴ) X =
      ∑ σ : Fin 2, (Real.sqrt (1 / 2) • rep j (iota σ • A)) * X *
        (Real.sqrt (1 / 2) • rep j (iota σ • A))ᵀ := by
  classical
  ext U V
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hconj : ∀ (x y : ∀ i, κin i), (A * Matrix.single x y (1 : ℂ) * Aᴴ) (fun i => (U i).2)
      (fun i => (V i).2) = A (fun i => (U i).2) x * starRingEnd ℂ (A (fun i => (V i).2) y) := by
    intro x y
    rw [Matrix.mul_apply]
    have h1 : ∀ c, (A * Matrix.single x y (1 : ℂ)) (fun i => (U i).2) c =
        if y = c then A (fun i => (U i).2) x else 0 := by
      intro c
      rw [Matrix.mul_apply]
      simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hc : y = c
      · simp [hc]
      · simp [hc]
    simp only [h1, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl
  set r : Fin 2 → (∀ i, Fin 2 × κo i) → (∀ i, Fin 2 × κin i) → ℝ := fun σ W w =>
    (iota σ * (A (fun i => (W i).2) (fun i => (w i).2) *
      (starRingEnd ℂ (iota (W j).1) * iota (w j).1))).re with hr
  have hrep : ∀ σ W w, (Real.sqrt (1 / 2) • rep j (iota σ • A)) W w =
      if ∀ i, i ≠ j → (w i).1 = (W i).1 then Real.sqrt (1 / 2) * r σ W w else 0 := by
    intro σ W w
    simp only [Matrix.smul_apply, smul_eq_mul, rep, Matrix.of_apply, hr]
    split_ifs
    · congr 2
      ring
    · simp
  rw [Matrix.sum_apply]
  simp only [mulXT, hrep]
  have hsum : ∀ σ : Fin 2, (∑ u, ∑ v, (if ∀ i, i ≠ j → (u i).1 = (U i).1 then Real.sqrt (1 / 2) * r σ U u else 0) *
      X u v * (if ∀ i, i ≠ j → (v i).1 = (V i).1 then Real.sqrt (1 / 2) * r σ V v else 0)) =
      ∑ a : Fin 2, ∑ x : ∀ i, κin i, ∑ a' : Fin 2, ∑ y : ∀ i, κin i,
        (1 / 2 : ℝ) * (r σ U (fun i => (if i = j then a else (U i).1, x i)) *
          X (fun i => (if i = j then a else (U i).1, x i)) (fun i => (if i = j then a' else (V i).1, y i)) *
            r σ V (fun i => (if i = j then a' else (V i).1, y i))) := by
    intro σ
    have e1 : ∀ u, (∑ v, (if ∀ i, i ≠ j → (u i).1 = (U i).1 then Real.sqrt (1 / 2) * r σ U u else 0) *
        X u v * (if ∀ i, i ≠ j → (v i).1 = (V i).1 then Real.sqrt (1 / 2) * r σ V v else 0)) =
        if ∀ i, i ≠ j → (u i).1 = (U i).1 then ∑ v, (if ∀ i, i ≠ j → (v i).1 = (V i).1 then
          (1 / 2 : ℝ) * (r σ U u * X u v * r σ V v) else 0) else 0 := by
      intro u
      split_ifs with hu
      · refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hv
        · rw [show (1 / 2 : ℝ) * (r σ U u * X u v * r σ V v) =
            (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) * (r σ U u * X u v * r σ V v) by rw [hsq]]
          ring
        · ring
      · simp
    simp only [e1]
    rw [sum_off j U]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    rw [sum_off j V]
  simp only [hsum]
  have swap5 : ∀ f : Fin 2 → Fin 2 → (∀ i, κin i) → Fin 2 → (∀ i, κin i) → ℝ,
      ∑ σ, ∑ a, ∑ x, ∑ a', ∑ y, f σ a x a' y = ∑ a, ∑ x, ∑ a', ∑ y, ∑ σ, f σ a x a' y := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
  rw [swap5]
  unfold realMap
  rw [Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
    (t := (Finset.univ : Finset (∀ i, κin i)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hU1 : (fun i => ((fun i => (if i = j then a else (U i).1, x i)) i).2) = x := rfl
  have hV1 : (fun i => ((fun i => (if i = j then a' else (V i).1, y i)) i).2) = y := rfl
  have hU2 : ((fun i => (if i = j then a else (U i).1, x i)) j).1 = a := by simp
  have hV2 : ((fun i => (if i = j then a' else (V i).1, y i)) j).1 = a' := by simp
  simp only [hr, hU2, hV2, if_true]
  have h2 := two_sum_re (A (fun i => (U i).2) x * (starRingEnd ℂ (iota (U j).1) * iota a))
    (A (fun i => (V i).2) y * (starRingEnd ℂ (iota (V j).1) * iota a'))
  rw [show (∑ σ : Fin 2, 1 / 2 * ((iota σ * (A (fun i => (U i).2) (fun i => x i) *
        (starRingEnd ℂ (iota (U j).1) * iota a))).re *
        X (fun i => (if i = j then a else (U i).1, x i)) (fun i => (if i = j then a' else (V i).1, y i)) *
        (iota σ * (A (fun i => (V i).2) (fun i => y i) * (starRingEnd ℂ (iota (V j).1) * iota a'))).re)) =
      1 / 2 * X (fun i => (if i = j then a else (U i).1, x i)) (fun i => (if i = j then a' else (V i).1, y i)) *
        ∑ σ : Fin 2, (iota σ * (A (fun i => (U i).2) x * (starRingEnd ℂ (iota (U j).1) * iota a))).re *
          (iota σ * (A (fun i => (V i).2) y * (starRingEnd ℂ (iota (V j).1) * iota a'))).re by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring, h2]
  rw [hconj x y]
  have hP : A (fun i => (U i).2) x * starRingEnd ℂ (A (fun i => (V i).2) y) *
      (starRingEnd ℂ (iota (U j).1) * iota a * (starRingEnd ℂ (iota a') * iota (V j).1)) =
      A (fun i => (U i).2) x * (starRingEnd ℂ (iota (U j).1) * iota a) *
        starRingEnd ℂ (A (fun i => (V i).2) y * (starRingEnd ℂ (iota (V j).1) * iota a')) := by
    rw [map_mul, map_mul, Complex.conj_conj]
    ring
  rw [hP]
  ring

end C1Aux

namespace C1Aux

open A13Aux

variable {F : Type*} [Fintype F] [DecidableEq F] {κin κout : F → Type*}
  [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]

lemma realMap_congr (j : F) (E E' : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (h : ∀ Y, E Y = E' Y) : realMap j E = realMap j E' := by
  have : E = E' := funext h
  rw [this]

lemma realMap_sum {ι : Type*} (s : Finset ι) (j : F)
    (M : ι → Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ)
    (X : Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ) :
    realMap j (fun Y => ∑ k ∈ s, M k Y) X = ∑ k ∈ s, realMap j (M k) X := by
  have swap : ∀ f : Fin 2 → Fin 2 → (∀ i, κin i) → (∀ i, κin i) → ι → ℝ,
      ∑ a, ∑ a', ∑ x, ∑ y, ∑ k ∈ s, f a a' x y k = ∑ k ∈ s, ∑ a, ∑ a', ∑ x, ∑ y, f a a' x y k := by
    intro f
    calc ∑ a, ∑ a', ∑ x, ∑ y, ∑ k ∈ s, f a a' x y k
        = ∑ a, ∑ a', ∑ x, ∑ k ∈ s, ∑ y, f a a' x y k :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ a', ∑ k ∈ s, ∑ x, ∑ y, f a a' x y k :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      _ = ∑ a, ∑ k ∈ s, ∑ a', ∑ x, ∑ y, f a a' x y k :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ a, ∑ a', ∑ x, ∑ y, f a a' x y k := Finset.sum_comm
  ext U V
  rw [Matrix.sum_apply]
  unfold realMap
  simp only [Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  exact swap _

/-- Complete positivity of the relocalised map. -/
lemma realMap_CP {κo : F → Type*} [∀ i, Fintype (κo i)] (j : F)
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κo i) (∀ i, κo i) ℂ) (hE : IsCP E) :
    IsCP (realMap j E) := by
  obtain ⟨r, K, hK⟩ := hE
  refine ⟨r * 2, fun m => Real.sqrt (1 / 2) • rep j (iota (finProdFinEquiv.symm m).2 •
    K (finProdFinEquiv.symm m).1), fun X => ?_⟩
  rw [realMap_congr j E (fun Y => ∑ k, K k * Y * (K k)ᴴ) hK, realMap_sum]
  simp only [realMap_conj]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_eq_transpose_of_trivial]

end C1Aux

namespace C1Aux

open A13Aux

variable {F : Type*} [Fintype F] [DecidableEq F] {κin : F → Type*}
  [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]

lemma sum_update_two (j : F) (g : (F → Fin 2) → ℝ) :
    ∑ c : F → Fin 2, ∑ a : Fin 2, g (Function.update c j a) = 2 * ∑ c, g c := by
  have h1 : ∀ c : F → Fin 2, ∑ a : Fin 2, ((g (Function.update c j a) : ℝ) : ℂ) =
      ∑ c' : F → Fin 2, if ∀ i, i ≠ j → c' i = c i then ((g c' : ℝ) : ℂ) else 0 :=
    fun c => (sum_agree_off j c (fun c' => ((g c' : ℝ) : ℂ))).symm
  apply Complex.ofReal_injective
  push_cast
  simp only [h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have h2 : ∀ c : F → Fin 2, (if ∀ i, i ≠ j → c' i = c i then ((g c' : ℝ) : ℂ) else 0) =
      if ∀ i, i ≠ j → c i = c' i then ((g c' : ℝ) : ℂ) else 0 := by
    intro c
    have : (∀ i, i ≠ j → c' i = c i) ↔ (∀ i, i ≠ j → c i = c' i) :=
      ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
    simp only [this]
  simp only [h2]
  rw [sum_agree_off j c' (fun _ => ((g c' : ℝ) : ℂ))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Trace preservation of the relocalised map. -/
lemma realMap_TP {κo : F → Type*} [∀ i, Fintype (κo i)] [∀ i, DecidableEq (κo i)] (j : F)
    (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κo i) (∀ i, κo i) ℂ) (hE : IsTP E) :
    IsTP (realMap j E) := by
  classical
  intro X
  set I : (F → Fin 2) → Fin 2 → (∀ i, κin i) → (∀ i, Fin 2 × κin i) :=
    fun c a x i => (if i = j then a else c i, x i) with hI
  have hdiag : ∀ (c : F → Fin 2) (s : ∀ i, κo i),
      realMap j E X (phaseSplit F κo (c, s)) (phaseSplit F κo (c, s)) =
        (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ a' : Fin 2, ∑ x : ∀ i, κin i, ∑ y : ∀ i, κin i,
          X (I c a x) (I c a' y) * (E (Matrix.single x y 1) s s * (iota a * starRingEnd ℂ (iota a'))).re := by
    intro c s
    unfold realMap
    rw [Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 2
    have hc := iota_conj_mul (c j)
    show E (Matrix.single x y 1) s s * (starRingEnd ℂ (iota (c j)) * iota a *
      (starRingEnd ℂ (iota a') * iota (c j))) = _
    rw [show starRingEnd ℂ (iota (c j)) * iota a * (starRingEnd ℂ (iota a') * iota (c j)) =
      (starRingEnd ℂ (iota (c j)) * iota (c j)) * (iota a * starRingEnd ℂ (iota a')) by ring, hc, one_mul]
  have htr : ∀ x y : ∀ i, κin i, ∑ s : ∀ i, κo i, E (Matrix.single x y 1) s s =
      if x = y then 1 else 0 := by
    intro x y
    have := hE (Matrix.single x y 1)
    unfold Matrix.trace Matrix.diag at this
    rw [this]
    by_cases hxy : x = y
    · subst hxy; simp [Matrix.single_apply]
    · rw [if_neg hxy]
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.single_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact hxy (h1.trans h2.symm)
  have hre : ∀ a a' : Fin 2, (iota a * starRingEnd ℂ (iota a')).re = if a = a' then 1 else 0 := by
    intro a a'
    fin_cases a <;> fin_cases a' <;> simp [iota]
  -- the trace
  unfold Matrix.trace Matrix.diag
  rw [← (phaseSplit F κo).sum_comp, Fintype.sum_prod_type]
  simp only [hdiag]
  have step1 : ∀ c : F → Fin 2, ∑ s : ∀ i, κo i, (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ a' : Fin 2,
      ∑ x : ∀ i, κin i, ∑ y : ∀ i, κin i,
        X (I c a x) (I c a' y) * (E (Matrix.single x y 1) s s * (iota a * starRingEnd ℂ (iota a'))).re =
      (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ x : ∀ i, κin i, X (I c a x) (I c a x) := by
    intro c
    rw [← Finset.mul_sum]
    congr 1
    have hs : ∀ a a' x y, ∑ s : ∀ i, κo i,
        X (I c a x) (I c a' y) * (E (Matrix.single x y 1) s s * (iota a * starRingEnd ℂ (iota a'))).re =
        if a = a' ∧ x = y then X (I c a x) (I c a' y) else 0 := by
      intro a a' x y
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, htr x y]
      by_cases hxy : x = y
      · rw [if_pos hxy, one_mul, hre]
        by_cases haa : a = a'
        · rw [if_pos haa, if_pos ⟨haa, hxy⟩, mul_one]
        · rw [if_neg haa, if_neg (fun h => haa h.1), mul_zero]
      · rw [if_neg hxy, zero_mul, Complex.zero_re, mul_zero, if_neg (fun h => hxy h.2)]
    have swap : ∑ s : ∀ i, κo i, ∑ a : Fin 2, ∑ a' : Fin 2, ∑ x : ∀ i, κin i, ∑ y : ∀ i, κin i,
        X (I c a x) (I c a' y) * (E (Matrix.single x y 1) s s * (iota a * starRingEnd ℂ (iota a'))).re =
        ∑ a : Fin 2, ∑ a' : Fin 2, ∑ x : ∀ i, κin i, ∑ y : ∀ i, κin i, ∑ s : ∀ i, κo i,
        X (I c a x) (I c a' y) * (E (Matrix.single x y 1) s s * (iota a * starRingEnd ℂ (iota a'))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [swap]
    simp only [hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun y _ => if_neg (fun h => ha' h.1.symm)) (by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun y _ hy => if_neg (fun h => hy h.2.symm)) (by simp)]
    rw [if_pos ⟨rfl, rfl⟩]
  simp only [step1]
  have hIps : ∀ (c : F → Fin 2) (a : Fin 2) (x : ∀ i, κin i),
      I c a x = phaseSplit F κin (Function.update c j a, x) := by
    intro c a x
    funext i
    simp only [hI, phaseSplit, Equiv.coe_fn_mk]
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi, hi]
  simp only [hIps]
  rw [← Finset.mul_sum]
  rw [sum_update_two j (fun c' => ∑ x : ∀ i, κin i, X (phaseSplit F κin (c', x)) (phaseSplit F κin (c', x)))]
  rw [← (phaseSplit F κin).sum_comp, Fintype.sum_prod_type]
  ring

end C1Aux

open C1Aux A13Aux in
theorem solution :
    ∃ (Φ₀ : (n : ℕ) → (κ : Fin n → Type) → Matrix (∀ i, κ i) (∀ i, κ i) ℂ →
        Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (ΦE : ChannelMapFamily) (ΦM : SubchannelMapFamily),
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ), 1 ≤ n → IsDensity ρ → IsDensity (Φ₀ n κ ρ)) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
        IsCPTP E → IsCPTP (ΦE F κin κout E)) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
          [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : Type) [Fintype X]
          (N : X → Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
        ∑ x, (N x)ᴴ * N x = 1 →
        IsInstrument (fun x => ΦM F κ (fun Y => N x * Y * (N x)ᴴ))) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (S : Spaces n) (T : ℕ) (P : AdaptiveProtocol n S T), P.IsQT →
        ∀ ρ₀ : Matrix (∀ i, S.sp i) (∀ i, S.sp i) ℂ, IsDensity ρ₀ →
          ∀ r : P.Prefix, P.rqtProb ΦE ΦM (Φ₀ n S.sp ρ₀) r = P.qtProb ρ₀ r := by
  refine ⟨Φ0f, ΦEf, ΦMf, ?_, ?_, ?_, ?_⟩
  · intro n κ _ _ ρ hn hρ
    have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
    refine ⟨(nGammaPW_psd hn' ρ hρ.1).smul (by norm_num), ?_⟩
    show ((1 / 2 : ℝ) • nGammaPW ρ).trace = 1
    rw [Matrix.trace_smul, trace_nGammaPW hn, hρ.2, smul_eq_mul, Complex.one_re]
    norm_num
  · intro F _ _ hne κin κout _ _ _ _ E hE
    rw [ΦEf_eq E]
    exact ⟨realMap_CP _ E hE.1, realMap_TP _ E hE.2⟩
  · intro F _ _ hne κ _ _ X _ N hN
    have hM : ∀ x, ΦMf F κ (fun Y => N x * Y * (N x)ᴴ) =
        realMap (Classical.choice hne) (fun Y => N x * Y * (N x)ᴴ) := fun x => ΦEf_eq _
    simp only [hM]
    refine ⟨fun x => realMap_CP _ _ ⟨1, fun _ => N x, fun Y => by simp⟩, ?_⟩
    intro Z
    have hsum := realMap_sum Finset.univ (Classical.choice hne)
      (fun x => fun Y => N x * Y * (N x)ᴴ) Z
    beta_reduce
    rw [← hsum]
    apply realMap_TP
    intro Y
    rw [Matrix.trace_sum]
    have : ∀ x, (N x * Y * (N x)ᴴ).trace = ((N x)ᴴ * N x * Y).trace := by
      intro x
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul, hN, Matrix.one_mul]
  · intro n hn S T P hQT ρ₀ _ r
    exact main_ind hn P r hQT ρ₀
