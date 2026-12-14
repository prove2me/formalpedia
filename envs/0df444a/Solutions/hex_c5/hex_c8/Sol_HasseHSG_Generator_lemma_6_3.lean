-- Prove2me | solution 1 for HasseHSG.Generator.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:13:11.037982+00:00
-- url     : https://prove2.me/submissions/5eaa96ad-e204-46b5-ba3b-71eac112dc67

import Mathlib
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference
import Definitions.hex_5f.hex_fa.Def_HasseHSG_Generator_Wronskian

open HasseHSG.Generator

namespace P2M_c5c8e756

open MvPolynomial

section Specific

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

noncomputable def sigmaHom {n : ℕ} (a : Fin n → F) : BRing F n →+* BRing F n :=
  eval₂Hom (C.comp (Sring F)) (fun i => X i + C (cShift a i))

lemma sigmaB_eq {n : ℕ} (a : Fin n → F) (g : BRing F n) : sigmaB a g = sigmaHom a g := by
  rw [sigmaB, sigmaHom, coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [sigmaT_eq]

noncomputable def tauInv {n : ℕ} (a : Fin n → F) : BRing F n →+* BRing F n :=
  eval₂Hom (C.comp (RingHom.id (Fqt F))) (fun j => X j + C (-cShift a j))

lemma tauInv_sigmaHom {n : ℕ} (a : Fin n → F) (f : BRing F n) :
    tauInv a (sigmaHom a f) = map (Sring F) f := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [tauInv, sigmaHom]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [tauInv, sigmaHom]

lemma sigmaHom_injective {n : ℕ} (a : Fin n → F) : Function.Injective (sigmaHom a) := by
  intro f g hfg
  have h1 := congrArg (tauInv a) hfg
  rw [tauInv_sigmaHom, tauInv_sigmaHom] at h1
  exact MvPolynomial.map_injective _ (Sring F).injective h1

lemma sigmaG_injective {n : ℕ} (a : Fin n → F) :
    Function.Injective ((algebraMap (BRing F n) (LField F n)).comp (sigmaHom a)) :=
  (IsFractionRing.injective (BRing F n) (LField F n)).comp (sigmaHom_injective a)

/-- `σ_q` on `L` as a ring homomorphism. -/
noncomputable def sigmaLHom {n : ℕ} (a : Fin n → F) : LField F n →+* LField F n :=
  IsFractionRing.lift (sigmaG_injective a)

lemma sigmaL_eq {n : ℕ} (a : Fin n → F) (h : LField F n) : sigmaL a h = sigmaLHom a h := by
  conv_rhs => rw [← IsLocalization.mk'_sec (M := nonZeroDivisors (BRing F n)) (LField F n) h]
  rw [sigmaLHom, IsFractionRing.lift_mk', sigmaL, sigmaB_eq, sigmaB_eq]
  rfl

lemma Qd_ne_zero {n : ℕ} (a : Fin n → F) (d : ℕ) : Qd a d ≠ 0 := by
  rw [Qd, Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (Fq F)) (Fqt F)), QdPoly]
  rw [Finset.prod_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  have h1 : (1 - Polynomial.C (cF (a i)) * Polynomial.X : Polynomial (Fq F)) ≠ 0 := by
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 0) h0
    simp at this
  exact h1 (eq_zero_of_pow_eq_zero hi)

lemma cst_ne_zero {n : ℕ} (a : Fin n → F) (d : ℕ) :
    (embFqtL (Qd a d / ((cK (qVar F) - 1) * tVar F)) : LField F n) ≠ 0 := by
  have hinj : Function.Injective (embFqtL : Fqt F →+* LField F n) :=
    (IsFractionRing.injective (BRing F n) (LField F n)).comp (MvPolynomial.C_injective _ _)
  rw [Ne, map_eq_zero_iff _ hinj]
  refine div_ne_zero (Qd_ne_zero a d) (mul_ne_zero ?_ RatFunc.X_ne_zero)
  rw [sub_ne_zero]
  intro h
  have h2 : (qVar F) = 1 := (algebraMap (Fq F) (Fqt F)).injective (by rw [map_one]; exact h)
  have h3 : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) =
      algebraMap (Polynomial F) (RatFunc F) 1 := by
    rw [RatFunc.algebraMap_X, map_one]; exact h2
  have h4 := RatFunc.algebraMap_injective F h3
  have := congrArg Polynomial.natDegree h4
  simp at this

end Specific

section Generic

variable {L : Type*} [Field L] (σ : L →+* L) (c : L)

/-- Coefficients of `D^k` in terms of `σ^j`, where `D x = c (σ x - x)`. -/
def Lam : ℕ → ℕ → L
  | 0, j => if j = 0 then 1 else 0
  | (k + 1), j => c * ((if j = 0 then 0 else σ (Lam k (j - 1))) - Lam k j)

lemma Lam_zero_of_lt : ∀ k j : ℕ, k < j → Lam σ c k j = 0
  | 0, j, h => by simp [Lam, Nat.pos_iff_ne_zero.mp h]
  | (k + 1), j, h => by
    have hj : j ≠ 0 := by omega
    simp only [Lam, hj, if_false]
    rw [Lam_zero_of_lt k (j - 1) (by omega), Lam_zero_of_lt k j (by omega), map_zero, sub_zero,
      mul_zero]

lemma Lam_diag_ne_zero (hc : c ≠ 0) : ∀ k : ℕ, Lam σ c k k ≠ 0
  | 0 => by simp [Lam]
  | (k + 1) => by
    simp only [Lam, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Lam_zero_of_lt σ c k (k + 1) (by omega), sub_zero]
    exact mul_ne_zero hc ((map_ne_zero σ).mpr (Lam_diag_ne_zero hc k))

lemma iterate_eq (h : L) : ∀ k : ℕ, (fun x => c * (σ x - x))^[k] h =
    ∑ j ∈ Finset.range (k + 1), Lam σ c k j * (⇑σ)^[j] h
  | 0 => by simp [Lam]
  | (k + 1) => by
    rw [Function.iterate_succ_apply', iterate_eq h k]
    have e1 : ∀ j, Lam σ c (k+1) j =
        c * ((if j = 0 then 0 else σ (Lam σ c k (j - 1))) - Lam σ c k j) := fun j => rfl
    simp_rw [e1]
    rw [map_sum]
    simp_rw [mul_assoc c, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ (fun j => Lam σ c k j * _) (k + 1),
      Lam_zero_of_lt σ c k (k + 1) (by omega), zero_mul, add_zero]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Function.iterate_succ_apply' σ]

end Generic

end P2M_c5c8e756

open P2M_c5c8e756

theorem solution {F : Type*} [Field F] {n d : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) (m : ℕ) :
    ∃ Λ : Matrix (Fin m) (Fin m) (LField F n),
      (∀ i j : Fin m, i < j → Λ i j = 0) ∧ Λ.det ≠ 0 ∧
      ∀ g : Fin m → LField F n, wronskianMatrix a d g = Λ * qCasoratiMatrix a g := by
  set c : LField F n := embFqtL (Qd a d / ((cK (qVar F) - 1) * tVar F)) with hc
  set σ := sigmaLHom a with hσ
  have hc0 : c ≠ 0 := cst_ne_zero a d
  have hD : DqdL a d = fun x => c * (σ x - x) := by
    funext x
    rw [DqdL, sigmaL_eq]
  have hS : sigmaL a = ⇑σ := by
    funext x
    rw [sigmaL_eq]
  refine ⟨Matrix.of fun i j => Lam σ c i j, ?_, ?_, ?_⟩
  · intro i j hij
    exact Lam_zero_of_lt σ c i j hij
  · rw [Matrix.det_of_isLowerTriangular]
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Lam_diag_ne_zero σ c hc0 i
    · intro i j hij
      exact Lam_zero_of_lt σ c i j hij
  · intro g
    ext i j
    rw [Matrix.mul_apply, wronskianMatrix, qCasoratiMatrix, iterMatrix, iterMatrix, hD, hS]
    simp only [Matrix.of_apply]
    rw [iterate_eq σ c (g j) i]
    rw [Fin.sum_univ_eq_sum_range (fun l => Lam σ c i l * (⇑σ)^[l] (g j)) m]
    apply Finset.sum_subset
    · intro l hl
      rw [Finset.mem_range] at hl ⊢
      omega
    · intro l _ hl
      rw [Finset.mem_range, not_lt] at hl
      rw [Lam_zero_of_lt σ c i l (by omega), zero_mul]
