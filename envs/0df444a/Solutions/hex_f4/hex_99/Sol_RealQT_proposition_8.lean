-- Prove2me | solution 1 for RealQT.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:50.357034+00:00
-- url     : https://prove2.me/submissions/e4862a30-51b9-4bd4-9455-9db8f623c435

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_50.hex_81.Thm_RealQT_proposition_3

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

variable {n p m : ℕ}

lemma mu_zero (F : Type*) [Fintype F] : mu (fun _ : F => (0 : Fin 2)) = 1 := by
  simp [mu, iota]

lemma mu_single (F : Type*) [Fintype F] [DecidableEq F] (i0 : F) :
    mu (fun i : F => if i = i0 then (1 : Fin 2) else 0) = Complex.I := by
  unfold mu
  have : ∀ i, iota (if i = i0 then (1 : Fin 2) else 0) = if i = i0 then Complex.I else 1 := by
    intro i; split_ifs <;> simp [iota]
  simp only [this]
  rw [Finset.prod_ite_eq']
  simp

/-- `Γ̄` is injective. -/
lemma nGammaPW_injective {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [Nonempty F] (A B : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (h : nGammaPW A = nGammaPW B) : A = B := by
  classical
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨i0⟩ := ‹Nonempty F›
  ext x y
  have h0 := congrFun (congrFun h (phaseSplit F κ (fun _ => 0, x))) (phaseSplit F κ (fun _ => 0, y))
  have h1 := congrFun (congrFun h (phaseSplit F κ (fun _ => 0, x)))
    (phaseSplit F κ (fun i => if i = i0 then 1 else 0, y))
  rw [nGammaPW_apply hF, nGammaPW_apply hF] at h0 h1
  rw [mu_zero] at h0 h1
  rw [mu_single] at h1
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (Fintype.card F - 1) := by positivity
  simp only [map_one, one_mul, mul_one] at h0 h1
  have hre : (A x y).re = (B x y).re := by
    have := mul_left_cancel₀ hpos.ne' h0
    exact this
  have him : (A x y).im = (B x y).im := by
    have := mul_left_cancel₀ hpos.ne' h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at this
    linarith
  exact Complex.ext hre him

/-- Absorption on the left for any block. -/
lemma absorbL (F : Type*) [Fintype F] [DecidableEq F] [LinearOrder F] [Nonempty F]
    (κ : F → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    IbarPW F κ * nGammaPW A = nGammaPW A := by
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  set ps := phaseSplit F κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : F → Fin 2) (x1 y1 : ∀ i, κ i), IbarPW F κ (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu c) * mu c').re *
        (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hF c c' x1 y1
  have hG : ∀ (c c' : F → Fin 2) (x1 y1 : ∀ i, κ i), nGammaPW A (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (A x1 y1 * (starRingEnd ℂ (mu c) * mu c')).re :=
    fun c c' x1 y1 => nGammaPW_apply hF A c c' x1 y1
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hG, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact left_absorb F (A x y) a a'

lemma IbarPW_eq (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F) :
    IbarPW F κ = nGammaPW (1 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) := by
  unfold IbarPW nGammaPW
  rw [(proposition_A_7 _ hF).2.2.2.2.1]

lemma IbarPW_idem (F : Type*) [Fintype F] [DecidableEq F] [LinearOrder F] [Nonempty F]
    (κ : F → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    IbarPW F κ * IbarPW F κ = IbarPW F κ := by
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  have h := absorbL F κ (1 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
  rw [← IbarPW_eq F κ hF] at h
  exact h

lemma IbarPW_symm (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F) :
    (IbarPW F κ)ᵀ = IbarPW F κ := by
  rw [IbarPW_eq F κ hF]
  unfold nGammaPW
  rw [Matrix.transpose_reindex, ← (proposition_A_7 _ hF).2.2.1, Matrix.conjTranspose_one]

lemma one_sub_IbarPW_psd (F : Type*) [Fintype F] [DecidableEq F] [LinearOrder F] [Nonempty F]
    (κ : F → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    (1 - IbarPW F κ).PosSemidef := by
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  have hS := IbarPW_symm F κ hF
  have hI := IbarPW_idem F κ
  have e : 1 - IbarPW F κ = (1 - IbarPW F κ)ᴴ * (1 - IbarPW F κ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hI]
    abel
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end A13Aux

namespace A13Aux

variable {n p m : ℕ}

/-- The block matrices `1, …, 1, Ī_t, 1, …, 1`. -/
noncomputable def Wt (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (t : Fin m) :
    ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s) (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ :=
  Function.update (fun s => 1) t (IbarPW {i // b i = t} (fun i => κ i.1))

lemma Wt_entry_sum (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (hb : Function.Surjective b) (t s : Fin m)
    (a : {i // b i = s} → Fin 2) (x y : ∀ i : {i // b i = s}, κ i.1) :
    ∑ c : {i // b i = s} → Fin 2,
      ((Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (a, x))
        (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (c, y)) : ℝ) : ℂ) *
        starRingEnd ℂ (mu c) =
      (if x = y then 1 else 0) * starRingEnd ℂ (mu a) := by
  by_cases hst : s = t
  · subst hst
    haveI : Nonempty {i // b i = s} := by
      obtain ⟨i, hi⟩ := hb s
      exact ⟨⟨i, hi⟩⟩
    have hF : 1 ≤ Fintype.card {i // b i = s} := Fintype.card_pos
    simp only [Wt, Function.update_self]
    simp only [IbarPW_apply hF]
    by_cases hxy : x = y
    · simp only [hxy, if_true, mul_one, one_mul]
      have key := key_sum {i // b i = s} 1 (mu a)
      have e : ∀ c : {i // b i = s} → Fin 2,
          ((((1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) *
            (starRingEnd ℂ (mu a) * mu c).re : ℝ)) : ℂ) * starRingEnd ℂ (mu c) =
          starRingEnd ℂ (mu c * ((((1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) *
            (1 * (starRingEnd ℂ (mu c) * mu a)).re : ℝ)) : ℂ)) := by
        intro c
        rw [map_mul, Complex.conj_ofReal, one_mul]
        have : (starRingEnd ℂ (mu a) * mu c).re = (starRingEnd ℂ (mu c) * mu a).re := by
          rw [← Complex.conj_re (starRingEnd ℂ (mu c) * mu a)]
          simp [map_mul, mul_comm]
        rw [this]
        ring
      simp only [e]
      rw [← map_sum, key, one_mul]
    · simp only [hxy, if_false, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  · simp only [Wt, Function.update_of_ne hst, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have e : ∀ c : {i // b i = s} → Fin 2,
          ((if phaseSplit _ (fun i : {i // b i = s} => κ i.1) (a, x) =
              phaseSplit _ (fun i : {i // b i = s} => κ i.1) (c, x) then (1 : ℝ) else 0 : ℝ) : ℂ) *
            starRingEnd ℂ (mu c) = if a = c then starRingEnd ℂ (mu c) else 0 := by
        intro c
        by_cases hac : a = c
        · subst hac; simp
        · have : phaseSplit _ (fun i : {i // b i = s} => κ i.1) (a, x) ≠
              phaseSplit _ (fun i : {i // b i = s} => κ i.1) (c, x) := by
            intro h
            apply hac
            have := congrArg (fun z => z.1) ((phaseSplit _ _).injective h)
            exact this
          simp [this, hac]
      simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul]
    · have e : ∀ c : {i // b i = s} → Fin 2,
          phaseSplit _ (fun i : {i // b i = s} => κ i.1) (a, x) ≠
            phaseSplit _ (fun i : {i // b i = s} => κ i.1) (c, y) := by
        intro c h
        apply hxy
        have := congrArg (fun z => z.2) ((phaseSplit _ _).injective h)
        exact this
      simp [e, hxy]

/-- `(1 ⊗ ⋯ ⊗ Ī_t ⊗ ⋯ ⊗ 1) Ī = Ī`. -/
lemma single_absorb (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin m) (hb : Function.Surjective b) (t : Fin m) :
    blockKron (κ := fun i => Fin 2 × κ i) b (Wt κ b t) * IbarPW (Fin n) κ = IbarPW (Fin n) κ := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i),
      IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
          (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the remaining sum over phases
  set K : ℂ := (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * mu a' with hK
  have hterm : ∀ c : Fin n → Fin 2,
      blockKron (κ := fun i => Fin 2 × κ i) b (Wt κ b t) (ps (a, x)) (ps (c, y)) *
        ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      (K * ∏ s, (((Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
          (fun i => a i.1, fun i => x i.1))
        (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (fun i => c i.1, fun i => y i.1)) : ℝ) : ℂ) *
        starRingEnd ℂ (mu (fun i : {i // b i = s} => c i.1)))).re := by
    intro c
    rw [Finset.prod_mul_distrib, ← map_prod, ← mu_blocks b c, ← Complex.ofReal_prod]
    rw [show K * (((∏ s, Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
          (fun i => a i.1, fun i => x i.1))
        (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (fun i => c i.1, fun i => y i.1)) : ℝ) : ℂ) *
        starRingEnd ℂ (mu c)) =
        ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu c) * mu a')) *
          (((∏ s, Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
            (fun i => a i.1, fun i => x i.1))
          (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
            (fun i => c i.1, fun i => y i.1)) : ℝ) : ℂ)) by rw [hK]; ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    have hW : ∀ s, Wt κ b t s (fun i : {i // b i = s} => ps (a, x) i.1)
        (fun i : {i // b i = s} => ps (c, y) i.1) =
        Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
          (fun i => a i.1, fun i => x i.1))
        (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (fun i => c i.1, fun i => y i.1)) :=
      fun s => rfl
    simp only [blockKron, Matrix.of_apply, hW]
    ring
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum,
    sum_blocks b (fun s cs => (((Wt κ b t s (phaseSplit _ (fun i : {i // b i = s} => κ i.1)
          (fun i => a i.1, fun i => x i.1))
        (phaseSplit _ (fun i : {i // b i = s} => κ i.1) (cs, fun i => y i.1)) : ℝ) : ℂ) *
        starRingEnd ℂ (mu cs)))]
  simp only [Wt_entry_sum κ b hb t]
  rw [Finset.prod_mul_distrib, ← map_prod, ← mu_blocks b a]
  have hind : ∏ s, (if (fun i : {i // b i = s} => x i.1) = (fun i : {i // b i = s} => y i.1)
      then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hc; push_neg at hc; exact hxy (funext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ (b i)) ?_
      rw [if_neg]
      intro h
      exact hi (congrFun h ⟨i, rfl⟩)
  rw [hind]
  by_cases hxy : x = y
  · simp only [hxy, if_true, one_mul, mul_one]
    rw [hK, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * mu a' *
      starRingEnd ℂ (mu a) = (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (mu a) * mu a') by ring, Complex.re_ofReal_mul]
  · simp [hxy]

end A13Aux

namespace A13Aux

variable {n p m : ℕ}

lemma blockKron_update_sub {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (W : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ) (t : Fin m)
    (A B : Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℝ) :
    blockKron b (Function.update W t (A - B)) =
      blockKron b (Function.update W t A) - blockKron b (Function.update W t B) := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.sub_apply]
  have key : ∀ (C : Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℝ),
      ∏ s, Function.update W t C s (fun i => u i.1) (fun i => v i.1) =
        C (fun i => u i.1) (fun i => v i.1) *
          ∏ s ∈ Finset.univ.erase t, W s (fun i => u i.1) (fun i => v i.1) := by
    intro C
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [key, key, key, Matrix.sub_apply]
  ring

lemma nGammaPW_add {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A B : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    nGammaPW (A + B) = nGammaPW A + nGammaPW B := by
  unfold nGammaPW
  have := (proposition_A_7 _ hF).1 A B 1 1
  simp only [one_smul] at this
  rw [this]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]

lemma nGammaPW_smul {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F) (r : ℝ)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    nGammaPW (r • A) = r • nGammaPW A := by
  unfold nGammaPW
  have := (proposition_A_7 _ hF).1 A 0 r 0
  simp only [zero_smul, add_zero] at this
  rw [this]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]

lemma nGammaPW_zero {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F) :
    nGammaPW (0 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) = 0 := by
  have := nGammaPW_smul hF 0 (0 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
  simpa using this

/-- Any block factor `1 − Ī_t` is invisible to the images of states. -/
lemma kill (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (hb : Function.Surjective b) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (Z : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ) (t : Fin m) (c : ℝ)
    (hZ : Z t = c • (1 - IbarPW {i // b i = t} (fun i => κ i.1))) :
    (nGammaPW A * blockKron (κ := fun i => Fin 2 × κ i) b Z).trace = 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P : Matrix (BlockSpace (fun i => Fin 2 × κ i) b t) (BlockSpace (fun i => Fin 2 × κ i) b t) ℝ :=
    1 - IbarPW {i // b i = t} (fun i => κ i.1) with hP
  set E' := blockKron (κ := fun i => Fin 2 × κ i) b
    (Function.update (fun s => (1 : Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ)) t P) with hE'
  have hE'0 : E' * IbarPW (Fin n) κ = 0 := by
    rw [hE', hP, blockKron_update_sub, Function.update_eq_self,
      blockKron_oneG (κ := fun i => Fin 2 × κ i) (R := ℝ) b]
    rw [Matrix.sub_mul, Matrix.one_mul]
    have := single_absorb hn κ b hb t
    unfold Wt at this
    rw [this, sub_self]
  have hsplit : blockKron (κ := fun i => Fin 2 × κ i) b Z =
      blockKron (κ := fun i => Fin 2 × κ i) b (Function.update Z t (c • 1)) * E' := by
    rw [hE', blockKron_mulG]
    congr 1
    funext s
    by_cases hst : s = t
    · subst hst
      rw [Function.update_self, Function.update_self, hZ, Matrix.smul_mul, Matrix.one_mul]
    · rw [Function.update_of_ne hst, Function.update_of_ne hst, Matrix.mul_one]
  have habs : nGammaPW A = IbarPW (Fin n) κ * nGammaPW A := (absorbL (Fin n) κ A).symm
  rw [hsplit, ← Matrix.mul_assoc, Matrix.trace_mul_comm, habs, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hE'0, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

/-- Statistics against block products of images. -/
lemma stat_blocks (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (hb : Function.Surjective b)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : IsDensity ρ)
    (F : ∀ t, Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ) (hF : ∀ t, (F t).IsHermitian) :
    (ρ * blockKron b F).trace.re =
      ((1 / 2 : ℝ) • nGammaPW ρ * blockKron b (fun t => nGammaPW (F t))).trace := by
  rw [trace_stat hn κ ρ hρ (blockKron b F) (blockKron_herm' b F hF),
    block_identity hn κ b hb F]
  unfold rprodBlocks
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  set X := blockKron (κ := fun i => Fin 2 × κ i) b (fun t => nGammaPW (F t)) with hX
  set I := IbarPW (Fin n) κ with hI
  rw [show nGammaPW ρ * (I * X * I) = (nGammaPW ρ * I * X) * I by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (nGammaPW ρ * I * X) I,
    show I * (nGammaPW ρ * I * X) = (I * nGammaPW ρ * I) * X by simp only [Matrix.mul_assoc],
    hI, absorb hn κ ρ]

end A13Aux

namespace A13Aux

lemma blockKron_add2 {n m : ℕ} {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin m) (X Y : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ) :
    blockKron b (fun s => X s + Y s) =
      ∑ S : Fin m → Bool, blockKron b (fun s => if S s then X s else Y s) := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
  have h : ∀ s, X s (fun i => u i.1) (fun i => v i.1) + Y s (fun i => u i.1) (fun i => v i.1) =
      ∑ c : Bool, (if c then X s else Y s) (fun i => u i.1) (fun i => v i.1) := by
    intro s; rw [Fintype.sum_bool]; simp
  simp only [h]
  exact prod_sum_univ'' (fun s (c : Bool) =>
    (if c = true then X s else Y s) (fun i => u i.1) (fun i => v i.1))

end A13Aux

open A13Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    ∃ (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (E : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ →ₗ[ℝ]
        Matrix (BlockSpace (fun i => Fin 2 × κ i) bM t) (BlockSpace (fun i => Fin 2 × κ i) bM t) ℝ),
      Function.Injective M ∧
      (∀ ρ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ ρ, IsDensity ρ → IsOpIndep bS ρ → IsOpIndep bS (M ρ)) ∧
      (∀ t, Function.Injective (E t)) ∧
      (∀ t (α : Type) [Fintype α] (F : α → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
        IsPOVM F → IsPOVM (fun x => E t (F x))) ∧
      ∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
        (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
        IsDensity ρ → (∀ t, IsEffect (F t)) →
        (ρ * blockKron bM F).trace.re = (M ρ * blockKron bM (fun t => E t (F t))).trace := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hNt : ∀ t, Nonempty {i // bM i = t} := fun t => by
    obtain ⟨i, hi⟩ := hbM t
    exact ⟨⟨i, hi⟩⟩
  let M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
    { toFun := fun ρ => (1 / 2 : ℝ) • nGammaPW ρ
      map_add' := fun A B => by rw [nGammaPW_add hn', smul_add]
      map_smul' := fun r A => by
        rw [nGammaPW_smul hn', smul_comm]
        rfl }
  let P : ∀ t, Matrix (BlockSpace (fun i => Fin 2 × κ i) bM t)
      (BlockSpace (fun i => Fin 2 × κ i) bM t) ℝ :=
    fun t => 1 - IbarPW {i // bM i = t} (fun i => κ i.1)
  let d : Fin m → ℝ := fun t => (Fintype.card (BlockSpace κ bM t) : ℝ)
  let E : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ →ₗ[ℝ]
      Matrix (BlockSpace (fun i => Fin 2 × κ i) bM t) (BlockSpace (fun i => Fin 2 × κ i) bM t) ℝ :=
    fun t =>
    { toFun := fun F => nGammaPW F + (F.trace.re / d t) • P t
      map_add' := fun A B => by
        rw [nGammaPW_add (card_block_pos bM hbM t), Matrix.trace_add, Complex.add_re, add_div,
          add_smul]
        abel
      map_smul' := fun r A => by
        rw [nGammaPW_smul (card_block_pos bM hbM t), Matrix.trace_smul, Complex.smul_re,
          smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_div_assoc] }
  have hM : ∀ ρ, M ρ = (1 / 2 : ℝ) • nGammaPW ρ := fun ρ => rfl
  have hE : ∀ t F, E t F = nGammaPW F + (F.trace.re / d t) • P t := fun t F => rfl
  refine ⟨M, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity of the state map
    rw [injective_iff_map_eq_zero]
    intro A hA
    rw [hM] at hA
    have h0 : nGammaPW A = nGammaPW (0 : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) := by
      rw [nGammaPW_zero hn']
      have := congrArg (fun X => (2 : ℝ) • X) hA
      simpa [smul_smul] using this
    exact nGammaPW_injective A 0 h0
  · -- states go to states
    intro ρ hρ
    rw [hM]
    refine ⟨(nGammaPW_psd hn' ρ hρ.1).smul (by norm_num), ?_⟩
    rw [Matrix.trace_smul, nGammaPW_trace hn' ρ hρ.1.1, hρ.2, Complex.one_re, smul_eq_mul]
    norm_num
  · -- operational independence
    intro ρ hρ hind
    obtain ⟨σ, hσ, rfl⟩ := ((proposition_3.1 n κ p bS ρ hρ).mp hind)
    rw [hM]
    exact (image_product hn κ bS hbS σ hσ).2
  · -- injectivity of the effect maps
    intro t
    rw [injective_iff_map_eq_zero]
    intro G hG
    rw [hE] at hG
    have h1 : IbarPW {i // bM i = t} (fun i => κ i.1) *
        (nGammaPW G + (G.trace.re / d t) • P t) = nGammaPW G := by
      rw [Matrix.mul_add, absorbL, Matrix.mul_smul]
      have : IbarPW {i // bM i = t} (fun i => κ i.1) * P t = 0 := by
        simp only [P]
        rw [Matrix.mul_sub, Matrix.mul_one, IbarPW_idem, sub_self]
      rw [this, smul_zero, add_zero]
    rw [hG, Matrix.mul_zero] at h1
    have h2 : nGammaPW G = nGammaPW (0 : Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ) := by
      rw [← h1, nGammaPW_zero (card_block_pos bM hbM t)]
    exact nGammaPW_injective G 0 h2
  · -- POVMs go to POVMs
    intro t α _ F hF
    refine ⟨fun x => ?_, ?_⟩
    · show (E t (F x)).PosSemidef
      rw [hE]
      have htr : 0 ≤ (F x).trace.re := (Complex.nonneg_iff.mp (hF.1 x).trace_nonneg).1
      have hd : 0 ≤ d t := Nat.cast_nonneg _
      exact (nGammaPW_psd (card_block_pos bM hbM t) _ (hF.1 x)).add
        ((one_sub_IbarPW_psd _ _).smul (div_nonneg htr hd))
    · simp only [hE]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      have hs1 : ∑ x, nGammaPW (F x) = nGammaPW (∑ x, F x) := by
        unfold nGammaPW
        rw [← nGamma_sum _ (card_block_pos bM hbM t)]
        ext u v
        simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hs2 : ∑ x, (F x).trace.re / d t = (∑ x, F x).trace.re / d t := by
        rw [← Finset.sum_div, Matrix.trace_sum, Complex.re_sum]
      rw [hs1, hs2, hF.2, Matrix.trace_one, ← IbarPW_eq _ _ (card_block_pos bM hbM t)]
      simp only [P]
      by_cases hd : d t = 0
      · haveI : IsEmpty (BlockSpace κ bM t) := by
          have hd' : (Fintype.card (BlockSpace κ bM t) : ℝ) = 0 := hd
          have : Fintype.card (BlockSpace κ bM t) = 0 := by exact_mod_cast hd'
          exact Fintype.card_eq_zero_iff.mp this
        haveI : IsEmpty (BlockSpace (fun i => Fin 2 × κ i) bM t) := by
          obtain ⟨i, hi⟩ := isEmpty_pi.mp ‹IsEmpty (BlockSpace κ bM t)›
          exact isEmpty_pi.mpr ⟨i, inferInstance⟩
        ext u
        exact isEmptyElim u
      · have : ((Fintype.card (BlockSpace κ bM t) : ℂ)).re / d t = 1 := by
          rw [Complex.natCast_re]
          exact div_self hd
        rw [this, one_smul]
        abel
  · -- the statistics
    intro ρ F hρ hF
    rw [stat_blocks hn κ bM hbM ρ hρ F (fun t => (hF t).1.1), hM]
    simp only [hE]
    rw [blockKron_add2, Matrix.mul_sum, Matrix.trace_sum,
      Finset.sum_eq_single (fun _ => true)]
    · simp
    · intro S _ hS
      obtain ⟨t, ht⟩ : ∃ t, S t = false := by
        by_contra hc
        push_neg at hc
        exact hS (funext fun t => by simpa using hc t)
      rw [Matrix.smul_mul, Matrix.trace_smul]
      rw [kill hn κ bM hbM ρ _ t ((F t).trace.re / d t)
        (by simp only [ht, Bool.false_eq_true, if_false]; rfl), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
