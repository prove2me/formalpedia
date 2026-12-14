-- Prove2me | solution 1 for HasseHSG.Generator.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:31:35.334901+00:00
-- url     : https://prove2.me/submissions/7eef8c66-6f9d-4a3c-a2e7-3e027d2b8012

import Mathlib
import Definitions.hex_43.hex_1c.Def_KakeyaPolynomialMethods
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference

open HasseHSG.Generator

namespace P2M_c66c3266

open MvPolynomial

section Hasse

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

lemma coeff_hasse (i : σ →₀ ℕ) (P : MvPolynomial σ R) (b : σ →₀ ℕ) :
    (KakeyaHasse.hasse i P).coeff b = KakeyaHasse.multiChoose (b + i) i * P.coeff (b + i) := by
  rfl

lemma hasse_add (i : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    KakeyaHasse.hasse i (P + Q) = KakeyaHasse.hasse i P + KakeyaHasse.hasse i Q := by
  ext b
  simp [coeff_hasse, mul_add]

lemma hasse_C_mul (i : σ →₀ ℕ) (r : R) (P : MvPolynomial σ R) :
    KakeyaHasse.hasse i (C r * P) = C r * KakeyaHasse.hasse i P := by
  ext b
  simp only [coeff_hasse, coeff_C_mul]
  ring

lemma multiChoose_eq_zero_of_not_le (m i : σ →₀ ℕ) (h : ¬ i ≤ m) :
    (KakeyaHasse.multiChoose m i : R) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  unfold KakeyaHasse.multiChoose
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]

lemma hasse_monomial (i m : σ →₀ ℕ) (r : R) :
    KakeyaHasse.hasse i (monomial m r) = monomial (m - i) (KakeyaHasse.multiChoose m i * r) := by
  classical
  ext b
  rw [coeff_hasse, coeff_monomial, coeff_monomial]
  by_cases hm : m = b + i
  · subst hm
    simp
  · rw [if_neg hm, mul_zero]
    by_cases hb : m - i = b
    · rw [if_pos hb]
      have hle : ¬ i ≤ m := by
        intro hle
        apply hm
        rw [← hb, tsub_add_cancel_of_le hle]
      rw [multiChoose_eq_zero_of_not_le m i hle, zero_mul]
    · rw [if_neg hb]

lemma coeff_prod_translate (c : σ → R) (k : σ → ℕ) (b : σ →₀ ℕ) :
    coeff b (∏ j, (X j + C (c j)) ^ (k j)) = ∏ j, ((k j).choose (b j) : R) * c j ^ (k j - b j) := by
  classical
  have h1 : ∀ j, (X j + C (c j) : MvPolynomial σ R) ^ (k j) =
      ∑ e ∈ Finset.range (k j + 1), monomial (Finsupp.single j e) (((k j).choose e : R) * c j ^ (k j - e)) := by
    intro j
    rw [add_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [X_pow_eq_monomial, ← C_pow, ← map_natCast (C : R →+* MvPolynomial σ R), mul_assoc, ← C_mul,
      mul_comm, C_mul_monomial, mul_one, mul_comm]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod]
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  have hiff : ∀ x : σ → ℕ, (∑ i, Finsupp.single i (x i) = b) ↔ (x = ⇑b) := by
    intro x
    constructor
    · intro h
      funext i
      have := congrArg (fun g : σ →₀ ℕ => g i) h
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
    · intro h
      subst h
      ext i
      simp
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · rw [Fintype.mem_piFinset] at hb
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    rw [Finset.mem_range, not_lt] at hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma hasse_prod_translate (c : σ → R) (m γ : σ →₀ ℕ) :
    KakeyaHasse.hasse γ (∏ j, (X j + C (c j)) ^ (m j)) =
      C (KakeyaHasse.multiChoose m γ) * ∏ j, (X j + C (c j)) ^ (m j - γ j) := by
  ext b
  rw [coeff_hasse, coeff_C_mul, coeff_prod_translate c (fun j => m j) (b + γ),
    coeff_prod_translate c (fun j => m j - γ j) b]
  unfold KakeyaHasse.multiChoose
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Finsupp.add_apply]
  have e1 : m j - (b j + γ j) = m j - γ j - b j := by omega
  have e2 := Nat.choose_mul (n := m j) (k := b j + γ j) (s := γ j) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at e2
  rw [e1, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_mul, e2]

lemma hasse_eval₂_translate (S : R →+* R) (c : σ → R) (γ : σ →₀ ℕ) (f : MvPolynomial σ R) :
    KakeyaHasse.hasse γ (eval₂ (C.comp S) (fun j => X j + C (c j)) f) =
      eval₂ (C.comp S) (fun j => X j + C (c j)) (KakeyaHasse.hasse γ f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [hasse_monomial, eval₂_monomial, eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hasse_C_mul, hasse_prod_translate, map_mul]
    have hS : S (KakeyaHasse.multiChoose m γ) = KakeyaHasse.multiChoose m γ := by
      unfold KakeyaHasse.multiChoose
      rw [map_prod]
      simp only [map_natCast]
    rw [hS, C_mul]
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    ring
  | add p q hp hq =>
    rw [eval₂_add, hasse_add, hp, hq, hasse_add, eval₂_add]

end Hasse

section Sigma

variable {F : Type*} [Field F]

lemma eval₂_ne_zero (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p ≠ 0 := by
  have h1 : Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p =
      algebraMap (Polynomial K) (RatFunc K) (p.comp (Polynomial.C q * Polynomial.X)) := by
    rw [Polynomial.comp, Polynomial.hom_eval₂]
    simp
  rw [h1]
  intro h
  have h2 : p.comp (Polynomial.C q * Polynomial.X) = 0 :=
    RatFunc.algebraMap_injective K (h.trans (map_zero _).symm)
  rw [Polynomial.comp_eq_zero_iff] at h2
  rcases h2 with h2 | ⟨_, h3⟩
  · exact hp h2
  · have := congrArg (fun r => Polynomial.coeff r 1) h3
    simp at this
    exact hq this

/-- The substitution `t ↦ q t` on `F(q)(t)` as a ring homomorphism. -/
noncomputable def Sring (F : Type*) [Field F] : Fqt F →+* Fqt F :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom (algebraMap (Fq F) (Fqt F)) (cK (qVar F) * tVar F)) (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact eval₂_ne_zero (Fq F) (qVar F) RatFunc.X_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sigmaT_eq (g : Fqt F) : sigmaT g = Sring F g := by
  rw [Sring, RatFunc.liftRingHom_apply]
  rfl

end Sigma

end P2M_c66c3266

open P2M_c66c3266 in
theorem solution {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : BRing F n) (γ : Fin n →₀ ℕ) :
    KakeyaHasse.hasse γ (sigmaB a f) = sigmaB a (KakeyaHasse.hasse γ f) := by
  have key : ∀ g : BRing F n, sigmaB a g =
      MvPolynomial.eval₂ (MvPolynomial.C.comp (Sring F))
        (fun i => MvPolynomial.X i + MvPolynomial.C (cShift a i)) g := by
    intro g
    rw [sigmaB, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [sigmaT_eq]
  rw [key, key]
  exact hasse_eval₂_translate _ _ _ _
