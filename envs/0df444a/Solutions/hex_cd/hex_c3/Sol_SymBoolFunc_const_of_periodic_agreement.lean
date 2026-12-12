-- Prove2me | solution 1 for SymBoolFunc.const_of_periodic_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:51:03.49001+00:00
-- url     : https://prove2.me/submissions/6b64920e-138c-4bd2-a31b-0fe1e94ea012

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_a5.hex_cb.Thm_SymBoolFunc_periodic_dft

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K]

/-- The Euler differential operator, on polynomials. -/
noncomputable def eulerDerivative (P : K[X]) : K[X] := X * P.derivative

/-- `p(θ) F` with `θ = X d/dX`, defined by its finite polynomial expansion. -/
noncomputable def eulerPolynomialAction (p F : K[X]) : K[X] :=
  ∑ j ∈ range (p.natDegree + 1), C (p.coeff j) * (eulerDerivative^[j]) F

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

theorem polynomial_eq_of_eval_eq_off_one (P Q : K[X])
    (h : ∀ ν : K, ν ≠ 1 → P.eval ν = Q.eval ν) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.finite_singleton (1 : K)).infinite_compl.mono
  intro ν hν
  exact h ν (by simpa using hν)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform_le (n : ℕ) (f : ℂ[X]) : (binTransform n f).natDegree ≤ n := by
  unfold binTransform
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hl1 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)).natDegree ≤ 1 := by compute_degree
  have hl2 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)).natDegree ≤ 1 := by compute_degree
  calc _ ≤ (0 + k * 1) + (n - k) * 1 := by
        refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
        · exact add_le_add (natDegree_C (R := ℂ) _).le
            ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl1))
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl2)
    _ = n := by omega

/-- The binomial transform as a linear map. -/
noncomputable def binTransformLin (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := binTransform n
  map_add' f g := by
    simp only [binTransform, eval_add, mul_add, C_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [binTransform, RingHom.id_apply, mul_sum, smul_eq_C_mul]
    apply sum_congr rfl; intro k _
    rw [eval_mul, eval_C, show (n.choose k : ℂ) * (c * f.eval ((n : ℂ) - 2 * k)) =
      c * ((n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) by ring, C_mul]
    ring

theorem binTransform_sub (n : ℕ) (f g : ℂ[X]) :
    binTransform n (f - g) = binTransform n f - binTransform n g :=
  (binTransformLin n).map_sub f g

theorem binTransform_C {n : ℕ} (hn : 0 < n) (c : ℂ) : binTransform n (C c) = C c := by
  have h1 : C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X) + C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X) =
      1 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_add, show C (n : ℂ) - X + (C (n : ℂ) + X) = C (2 * n : ℂ) by
        rw [C_mul, C_ofNat]; ring,
      ← C_mul, show (1 / (2 * n : ℂ)) * (2 * n) = 1 by field_simp, C_1]
  have h := (add_pow (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X))
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) n).symm
  rw [h1, one_pow] at h
  rw [binTransform]
  simp only [eval_C]
  calc _ = C c * ∑ k ∈ range (n + 1), (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)) ^ k *
        (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) ^ (n - k) * (n.choose k : ℂ[X]) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; rw [C_mul, map_natCast]; ring
    _ = C c := by rw [h, mul_one]

theorem mem_degreeLT_succ_iff {n : ℕ} {f : ℂ[X]} :
    f ∈ degreeLT ℂ (n + 1) ↔ f.natDegree ≤ n := by
  rw [mem_degreeLT]
  by_cases hf : f = 0
  · simp [hf]
  · rw [degree_eq_natDegree hf]
    constructor
    · intro h; exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast Nat.lt_succ_of_le h

/-- Lemma `lem:binomial-transform`(a): the transform is a bijection of the polynomials of
degree at most `n`. -/
theorem binTransform_bijOn {n : ℕ} (hn : 0 < n) :
    Set.BijOn (binTransform n) {f | f.natDegree ≤ n} {f | f.natDegree ≤ n} := by
  have hinj : Set.InjOn (binTransform n) {f | f.natDegree ≤ n} := by
    intro f hf g hg hfg
    have h0 : binTransform n (f - g) = 0 := by rw [binTransform_sub, hfg, sub_self]
    have hd : (f - g).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hf hg)
    have h1 := natDegree_binTransform hn hd
    rw [h0, natDegree_zero] at h1
    have hc : f - g = C ((f - g).coeff 0) := eq_C_of_natDegree_eq_zero h1.symm
    rw [hc, binTransform_C hn, C_eq_zero] at h0
    rw [h0, C_0, sub_eq_zero] at hc
    exact hc
  refine ⟨fun f _ ↦ natDegree_binTransform_le n f, hinj, ?_⟩
  let L : degreeLT ℂ (n + 1) →ₗ[ℂ] degreeLT ℂ (n + 1) :=
    (binTransformLin n).restrict
      (fun f _ ↦ mem_degreeLT_succ_iff.2 (natDegree_binTransform_le n f))
  have : FiniteDimensional ℂ (degreeLT ℂ (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (n + 1)).symm
  have hLinj : Function.Injective L := fun a b hab ↦ Subtype.ext
    (hinj (mem_degreeLT_succ_iff.1 a.2) (mem_degreeLT_succ_iff.1 b.2) (congrArg Subtype.val hab))
  have hLsurj := LinearMap.injective_iff_surjective.mp hLinj
  intro G hG
  obtain ⟨f, hf⟩ := hLsurj ⟨G, mem_degreeLT_succ_iff.2 hG⟩
  exact ⟨f.1, mem_degreeLT_succ_iff.1 f.2, congrArg Subtype.val hf⟩

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

/-- `M_{n,k}(G)(z) = ∑_{i ≤ k} G_i (n(1+z))^i (1-z)^{k-i}`, the polynomial `(1-z)^k G(x(z))`. -/
noncomputable def mobiusPoly (n k : ℕ) (G : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (k + 1), C (G.coeff i) * (C (n : ℂ) * (1 + X)) ^ i * (1 - X) ^ (k - i)

theorem mobiusPoly_eval (n : ℕ) {k : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 1) : (mobiusPoly n k G).eval z = (1 - z) ^ k * G.eval (xCoord n z) := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [mobiusPoly, eval_finsetSum, G.eval_eq_sum_range' (Nat.lt_succ_of_le hG), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_sub, xCoord]
  rw [div_pow, show (1 - z) ^ k = (1 - z) ^ (k - i) * (1 - z) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

theorem testGF_eq_mobiusPoly {n : ℕ} (hn : 0 < n) (f : ℂ[X]) :
    testGF n f = mobiusPoly n n (binTransform n f) := by
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [testGF_eval hn f hz, mobiusPoly_eval n (natDegree_binTransform_le n f) hz]

theorem mobiusPoly_dvd_one {n j : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ j) (hj : j ≤ n) :
    (X - C 1) ^ (n - j) ∣ mobiusPoly n n G := by
  apply Finset.dvd_sum
  intro i hi
  by_cases hij : i ≤ j
  · apply Dvd.dvd.mul_left
    have h1 : (1 - X : ℂ[X]) ^ (n - i) = (-1) ^ (n - i) * (X - C 1) ^ (n - j) *
        (X - C 1) ^ (j - i) := by
      rw [mul_assoc, ← pow_add, show n - j + (j - i) = n - i by omega, ← mul_pow, C_1]
      ring
    rw [h1]
    exact (dvd_mul_left _ _).mul_right _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul, zero_mul]
    exact dvd_zero _

theorem pow_sub_dvd_iterate_eulerDerivative {F : ℂ[X]} {a : ℂ} {m : ℕ}
    (h : (X - C a) ^ m ∣ F) (j : ℕ) : (X - C a) ^ (m - j) ∣ (eulerDerivative^[j]) F := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', eulerDerivative, show m - (j + 1) = m - j - 1 by omega]
    exact (pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left X

/-- If `(X - a)^m ∣ F` and `deg p < m`, then `[p(ϑ) F]_{ν=a} = 0`. -/
theorem eulerPolynomialAction_eval_eq_zero_of_dvd {F p : ℂ[X]} {a : ℂ} {m : ℕ}
    (h : (X - C a) ^ m ∣ F) (hp : p.natDegree < m) :
    (eulerPolynomialAction p F).eval a = 0 := by
  rw [eulerPolynomialAction, eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  have hj' : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hp
  obtain ⟨Q, hQ⟩ := pow_sub_dvd_iterate_eulerDerivative h j
  have hpos : m - j ≠ 0 := by omega
  simp [hQ, hpos]

/-- Lemma `lem:binomial-transform`(c): the term of the root `1` vanishes when
`deg f < n - deg p_1`. -/
theorem eulerPolynomialAction_testGF_one_eq_zero {n : ℕ} {f p : ℂ[X]}
    (hdeg : f.natDegree + p.natDegree < n) :
    (eulerPolynomialAction p (testGF n f)).eval 1 = 0 := by
  have hn : 0 < n := by omega
  apply eulerPolynomialAction_eval_eq_zero_of_dvd (m := n - f.natDegree) _ (by omega)
  rw [testGF_eq_mobiusPoly hn]
  exact mobiusPoly_dvd_one (natDegree_binTransform hn (by omega)).le (by omega)

theorem xCoord_add_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    xCoord n z + n ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  rw [div_add' _ _ _ h2]
  refine div_ne_zero ?_ h2
  intro h
  apply hn'
  linear_combination h / 2

theorem lamCoord_xCoord {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    lamCoord n (xCoord n z) = z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := xCoord_add_ne_zero hn hz
  unfold lamCoord
  rw [div_eq_iff h3]
  unfold xCoord
  field_simp
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem testPairing_of_dft (n : ℕ) (f : ℂ[X]) {Q : ℕ} (ζ c : ℕ → ℂ) {a : ℤ → ℂ}
    (ha : ∀ k : ℕ, k ≤ n → a k = ∑ j ∈ range Q, c j * ζ j ^ k) :
    testPairing n f a = ∑ j ∈ range Q, c j * (testGF n f).eval (ζ j) := by
  rw [testPairing]
  have e : ∀ j, (testGF n f).eval (ζ j) = ∑ k ∈ range (n + 1),
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) * ζ j ^ k := fun j ↦ by
    simp only [testGF, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [ha k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Full agreement with a `Q`-periodic recurrence forces a constant sign word (Section 10.2,
"Full agreement is impossible"). -/
theorem const_of_periodic_agreement__sol {n Q r : ℕ} (hn : 0 < n) (hQ : 0 < Q) (hQn : Q ≤ n + 1)
    (hQr : Q ≤ r) {y Z : ℤ → ℂ} (hper : ∀ k, y (k + Q) = y k)
    (hagree : ∀ k : ℕ, k ≤ n → y k = Z k)
    (hvan : ∀ f : ℂ[X], f.degree < r → testPairing n f Z = 0) :
    ∀ k : ℕ, k ≤ n → Z k = Z 0 := by
  classical
  obtain ⟨c, hc⟩ := periodic_dft hQ hper
  set ω := Complex.exp (2 * Real.pi * Complex.I / Q) with hω
  have hprim : IsPrimitiveRoot ω Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  set ζ : ℕ → ℂ := fun j ↦ ω ^ j with hζ
  have hζ1 : ∀ j ∈ range Q, j ≠ 0 → ζ j ≠ 1 := fun j hj hj0 h ↦ by
    have := (hprim.pow_eq_one_iff_dvd j).mp h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) this
    exact absurd (mem_range.mp hj) (by omega)
  -- every nonconstant Fourier coefficient vanishes
  have hc0 : ∀ j ∈ range Q, j ≠ 0 → c j = 0 := by
    intro j hj hj0
    set s := (range Q).erase 0 with hs
    set v : ℕ → ℂ := fun i ↦ xCoord n (ζ i) with hv
    have hinj : Set.InjOn v s := by
      intro i₁ hi₁ i₂ hi₂ h
      have h1 := hζ1 i₁ (mem_of_mem_erase hi₁) (ne_of_mem_erase hi₁)
      have h2 := hζ1 i₂ (mem_of_mem_erase hi₂) (ne_of_mem_erase hi₂)
      have := congrArg (lamCoord n) h
      simp only [hv, lamCoord_xCoord hn h1, lamCoord_xCoord hn h2] at this
      exact hprim.pow_inj (mem_range.mp (mem_of_mem_erase hi₁))
        (mem_range.mp (mem_of_mem_erase hi₂)) this
    have hjs : j ∈ s := mem_erase.mpr ⟨hj0, hj⟩
    set G := Lagrange.basis s v j with hG
    have hGdeg : G.natDegree = Q - 2 := by
      rw [hG, Lagrange.natDegree_basis hinj hjs, hs, card_erase_of_mem (mem_range.mpr hQ),
        card_range]
      omega
    obtain ⟨f, hf, hfG⟩ := (binTransform_bijOn hn).surjOn
      (show G ∈ {f : ℂ[X] | f.natDegree ≤ n} by
        simp only [Set.mem_ofPred_eq, hGdeg]; omega)
    simp only [Set.mem_ofPred_eq] at hf
    have hfdeg : f.natDegree = Q - 2 := by
      rw [← hGdeg, ← hfG, natDegree_binTransform hn hf]
    have hpair_Z : testPairing n f Z = 0 := hvan f
      ((degree_le_natDegree).trans_lt (by rw [hfdeg]; exact_mod_cast (by omega : Q - 2 < r)))
    have hpair_y : testPairing n f y = testPairing n f Z := by
      rw [testPairing, testPairing]
      exact sum_congr rfl fun k hk ↦ by
        rw [hagree k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hdft := testPairing_of_dft n f ζ c (Q := Q) (a := y) (fun k _ ↦ by rw [hc k])
    have heval : ∀ i ∈ range Q, (testGF n f).eval (ζ i) =
        if i = j then (1 - ζ j) ^ n else 0 := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : ζ 0 = 1 := by simp [hζ]
        rw [h1, ite_eq_right (Ne.symm hj0)]
        have := eulerPolynomialAction_testGF_one_eq_zero (n := n) (f := f) (p := 1)
          (by rw [hfdeg, natDegree_one]; omega)
        simpa [eulerPolynomialAction] using this
      · rw [testGF_eval hn f (hζ1 i hi hi0), hfG]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          have := Lagrange.eval_basis_self hinj hjs
          simp only [hv] at this
          rw [hG, this, mul_one]
        · rw [ite_eq_right hij]
          have := Lagrange.eval_basis_of_ne (v := v) (Ne.symm hij) (mem_erase.mpr ⟨hi0, hi⟩)
          simp only [hv] at this
          rw [hG, this, mul_zero]
    rw [hdft, sum_congr rfl fun i hi ↦ by rw [heval i hi], hpair_Z] at hpair_y
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range.mpr (mem_range.mp hj), ite_true]
      at hpair_y
    have hne : (1 - ζ j) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hζ1 j hj hj0)))
    exact (mul_eq_zero.mp hpair_y).resolve_right hne
  -- hence `y` is constant on `0..n`
  have hyconst : ∀ k : ℕ, y k = c 0 := by
    intro k
    rw [hc k, sum_eq_single 0 (fun j hj hj0 ↦ by rw [hc0 j hj hj0, zero_mul])
      (fun h ↦ absurd (mem_range.mpr hQ) h)]
    simp
  intro k hk
  have h0 := hagree 0 (Nat.zero_le _)
  have h0' := hyconst 0
  rw [Nat.cast_zero] at h0 h0'
  rw [← hagree k hk, ← h0, hyconst k, h0']

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.const_of_periodic_agreement__sol := @SymBoolFunc.const_of_periodic_agreement__sol
