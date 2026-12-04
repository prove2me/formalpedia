-- Prove2me | solution 1 for BeatingGV42.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:25.993795+00:00
-- url     : https://prove2.me/submissions/dab9a87a-b589-4274-99fb-b39fa06fee23

import Mathlib
import Definitions.hex_a8.hex_64.Def_BeatingGV42_numPlaces
import Definitions.hex_aa.hex_87.Def_BeatingGV42_classNumber
import Definitions.hex_f1.hex_64.Def_BeatingGV42_zeta
import Definitions.hex_a5.hex_ea.Def_BeatingGV42_FunctionFieldOver
import Theorems.hex_e7.hex_c0.Thm_AlgebraicCurve_exists_LPolynomial_of_finite
import Theorems.hex_25.hex_c2.Thm_AlgebraicCurve_sum_divisors_mul_card_places_lt_of_even
import Theorems.hex_f5.hex_92.Thm_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places
import Theorems.hex_f0.hex_7b.Thm_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum
import Theorems.hex_d1.hex_71.Thm_AlgebraicCurve_LPolynomial_eval_one_eq_natCard_pic0
import Definitions.hex_79.hex_7d.Def_BeatingGV42_IsAsympExact
universe u

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve Polynomial

namespace BeatingGV42.Dev.BZ

/-! ## Power series: the operator `X d/dX` -/

noncomputable def theta (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n f

@[simp] lemma coeff_theta (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℂ) * PowerSeries.coeff n f := by
  simp [theta]

lemma theta_mul (f g : PowerSeries ℂ) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  rw [coeff_theta, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_theta, coeff_theta, ← hp]
  push_cast
  ring

noncomputable def geo (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else a ^ n

lemma geo_mul (a : ℂ) : geo a * (1 - PowerSeries.C a * PowerSeries.X) =
    PowerSeries.C a * PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub, show geo a * (PowerSeries.C a * PowerSeries.X)
      = PowerSeries.C a * (geo a * PowerSeries.X) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [geo]
  rw [PowerSeries.coeff_succ_mul_X]
  rcases n with _ | n
  · simp [geo]
  · simp [geo, PowerSeries.coeff_X, pow_succ]
    ring

lemma theta_one_sub (a : ℂ) :
    theta (1 - PowerSeries.C a * PowerSeries.X) =
      - (geo a * (1 - PowerSeries.C a * PowerSeries.X)) := by
  rw [geo_mul]
  ext n
  rw [coeff_theta, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp
  · simp

lemma theta_prod (s : Multiset ℂ) :
    theta ((s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod) =
      - (s.map geo).sum * (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction with
  | empty =>
    ext n
    rcases n with _ | n <;> simp [theta]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [theta_mul, ih, theta_one_sub]
    ring

lemma coeff_sum_geo (s : Multiset ℂ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (s.map geo).sum = (s.map fun a => a ^ n).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp [geo, hn]

/-! ## Reciprocal roots -/

lemma reverse_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun a => X - C a).prod).reverse = (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, reverse_C]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [reverse_mul_of_domain, ih]
    congr 1
    have h : (X - C a : ℂ[X]) = X + C (-a) := by rw [map_neg, sub_eq_add_neg]
    rw [h, reverse_add_C]
    have hX : (X : ℂ[X]).reverse = 1 := by
      have := reverse_mul_X (1 : ℂ[X])
      rw [one_mul] at this
      rw [this, ← C_1, reverse_C]
    rw [hX, natDegree_X, pow_one, map_neg]
    ring

lemma exists_factor (L : ℂ[X]) (h0 : L.coeff 0 = 1) :
    ∃ s : Multiset ℂ, Multiset.card s = L.natDegree ∧
      L = (s.map fun a => 1 - C a * X).prod := by
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have htr : L.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.2 (Or.inr (by rw [h0]; exact one_ne_zero))
  have hmonic : L.reverse.Monic := by
    unfold Monic
    rw [reverse_leadingCoeff, trailingCoeff, htr, h0]
  have hdeg : L.reverse.natDegree = L.natDegree := by
    rw [reverse_natDegree, htr, Nat.sub_zero]
  have hsplit := (IsAlgClosed.splits L.reverse)
  refine ⟨L.reverse.roots, ?_, ?_⟩
  · rw [← hdeg]
    exact (splits_iff_card_roots.1 hsplit)
  · have h1 := hsplit.eq_prod_roots_of_monic hmonic
    rw [← reverse_prod_X_sub_C, ← h1]
    have hrr : L.reverse.reverse = L := by
      ext n
      rw [coeff_reverse, coeff_reverse]
      have : L.reverse.natDegree = L.natDegree := hdeg
      rw [this, revAt_invol]
    exact hrr.symm

/-! ## Dirichlet: power sums with a root outside the unit disc are unbounded -/

lemma exists_pow_near_one {n : ℕ} (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (K : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ k, K ≤ k ∧ 1 ≤ k ∧ ∀ i, ‖u i ^ k - 1‖ < ε := by
  let v : ℕ → (Fin n → ℂ) := fun k i => u i ^ k
  have hv : ∀ k, v k ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [v, norm_pow, hu i]
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).tendsto_subseq hv
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨J, hJ⟩ := hc ε hε
  have hge : K + 1 ≤ φ (J + (K + 1) + φ J) - φ J := by
    have h1 : ∀ a b : ℕ, φ a + b ≤ φ (a + b) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        have := hφ (Nat.lt_succ_self (a + b))
        rw [show a + (b + 1) = (a + b).succ by omega]
        omega
    have := h1 J (K + 1 + φ J)
    rw [show J + (K + 1 + φ J) = J + (K + 1) + φ J by omega] at this
    omega
  set b := J + (K + 1) + φ J with hb
  refine ⟨φ b - φ J, by omega, by omega, fun i => ?_⟩
  have h := hJ b (by omega) J le_rfl
  have h2 := (dist_le_pi_dist (v (φ b)) (v (φ J)) i).trans_lt h
  rw [dist_eq_norm] at h2
  have e : u i ^ φ b = u i ^ φ J * u i ^ (φ b - φ J) := by
    rw [← pow_add]; congr 1; omega
  have : v (φ b) i - v (φ J) i = u i ^ φ J * (u i ^ (φ b - φ J) - 1) := by
    simp only [v, e]; ring
  rw [this, norm_mul, norm_pow, hu i, one_pow, one_mul] at h2
  exact h2

lemma norm_le_one_of_powerSum_bounded {n : ℕ} (β : Fin n → ℂ) (C : ℝ) (K : ℕ)
    (h : ∀ k, K ≤ k → |(∑ i, β i ^ k).re| ≤ C) : ∀ i, ‖β i‖ ≤ 1 := by
  intro i0
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * C) hcon
  let u : Fin n → ℂ := fun i => if β i = 0 then 1 else β i / (‖β i‖ : ℂ)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases hi : β i = 0
    · simp [u, hi]
    · simp [u, hi]
  obtain ⟨k, hk, hk1, hnear⟩ := exists_pow_near_one u hu (max K M) (1 / 2) (by norm_num)
  have hterm : ∀ i, ‖β i‖ ^ k / 2 ≤ (β i ^ k).re := by
    intro i
    by_cases hi : β i = 0
    · simp [hi, zero_pow (by omega : k ≠ 0)]
    have hn : (‖β i‖ : ℂ) ≠ 0 := by simpa using hi
    have e : β i ^ k = ((‖β i‖ ^ k : ℝ) : ℂ) * u i ^ k := by
      simp only [u, if_neg hi, div_pow]
      push_cast
      field_simp
    have hre : 1 / 2 ≤ (u i ^ k).re := by
      have := hnear i
      have h2 := (Complex.abs_re_le_norm (u i ^ k - 1)).trans_lt this
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
      linarith [h2.1]
    rw [e, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left hre (pow_nonneg (norm_nonneg (β i)) k)
    linarith
  have h1 : ‖β i0‖ ^ k / 2 ≤ (∑ i, β i ^ k).re := by
    rw [Complex.re_sum]
    refine (hterm i0).trans
      (Finset.single_le_sum (f := fun i => (β i ^ k).re) (fun i _ => ?_) (Finset.mem_univ i0))
    exact le_trans (by positivity) (hterm i)
  have h2 := (le_abs_self _).trans (h k (le_trans (le_max_left _ _) hk))
  have h3 : ‖β i0‖ ^ M ≤ ‖β i0‖ ^ k :=
    pow_le_pow_right₀ hcon.le (le_trans (le_max_right _ _) hk)
  linarith

/-! ## The function field -/

section FF

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

noncomputable def Npts (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors n, d * BeatingGV42.numPlaces k F d

omit [IsCurveOver k F] [Algebra.EssFiniteType k F] [Finite k] in
lemma Npts_eq (n : ℕ) :
    Npts k F n = ∑ d ∈ Nat.divisors n, d * Nat.card {v : Place k F | v.deg = d} := rfl

/-- The data of the L-polynomial, its reciprocal roots and the point counts. -/
structure ZData (g : ℕ) (q : ℕ) where
  α : Fin (2 * g) → ℂ
  Lc : ℕ → ℤ
  hnorm : ∀ i, ‖α i‖ = Real.sqrt q
  hN : ∀ n, 1 ≤ n → (Npts k F n : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n
  hprod : ∀ t : ℂ, ∑ j ∈ Finset.range (2 * g + 1), (Lc j : ℂ) * t ^ j = ∏ i, (1 - α i * t)
  hfe : ∀ i ≤ 2 * g, Lc (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * Lc i
  hh : (∑ j ∈ Finset.range (2 * g + 1), Lc j) = BeatingGV42.classNumber k F
  hZ : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ => (BeatingGV42.effCount k F n : ℤ)) =
        PowerSeries.mk (fun j => if j ≤ 2 * g then Lc j else 0)

lemma exists_zdata (hC : ConstantsAreBase k F) :
    Nonempty (ZData k F (genusFF k F) (Nat.card k)) := by
  obtain ⟨L, hdeg, h0, hfe, hZ⟩ := AlgebraicCurve.exists_LPolynomial_of_finite k F hC
  set g := genusFF k F with hg
  set q := Nat.card k with hq
  have hq1 : 1 < q := Finite.one_lt_card
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have htop : L.coeff (2 * g) = (q : ℤ) ^ g := by
    have := hfe 0 (by omega)
    simpa [h0] using this
  have hnat : L.natDegree = 2 * g := by
    refine le_antisymm hdeg (le_natDegree_of_ne_zero ?_)
    rw [htop]
    exact pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  set LC : ℂ[X] := L.map (Int.castRingHom ℂ) with hLC
  have hLCdeg : LC.natDegree = 2 * g := by rw [hLC, natDegree_map_eq_of_injective hinj, hnat]
  obtain ⟨s, hs, hfac⟩ := exists_factor LC (by simp [hLC, h0])
  rw [hLCdeg] at hs
  have hlen : s.toList.length = 2 * g := by rw [Multiset.length_toList, hs]
  let α : Fin (2 * g) → ℂ := fun i => s.toList.get (Fin.cast hlen.symm i)
  have hsα : s = (Finset.univ : Finset (Fin (2 * g))).val.map α := by
    have h1 : List.ofFn α = s.toList := by
      apply List.ext_get
      · simp [hlen]
      · intro n h1 h2
        simp [α]
    rw [Fin.univ_val_map, h1, Multiset.coe_toList]
  have hsum : ∀ f : ℂ → ℂ, (s.map f).sum = ∑ i, f (α i) := by
    intro f
    rw [hsα, Multiset.map_map]
    rfl
  have hprodm : ∀ {M : Type} [CommMonoid M] (f : ℂ → M), (s.map f).prod = ∏ i, f (α i) := by
    intro M _ f
    rw [hsα, Multiset.map_map]
    rfl
  have hprodC : ∀ t : ℂ, LC.eval t = ∏ i, (1 - α i * t) := by
    intro t
    rw [hfac, eval_multiset_prod, Multiset.map_map, hprodm]
    simp
  have hevalsum : ∀ t : ℂ, LC.eval t = ∑ j ∈ Finset.range (2 * g + 1), (L.coeff j : ℂ) * t ^ j := by
    intro t
    rw [eval_eq_sum_range, hLCdeg]
    simp [hLC]
  -- product of the roots
  have hαprod : ∏ i, (-α i) = ((q : ℂ)) ^ g := by
    have hlead : ∀ t : Multiset ℂ, (∀ a ∈ t, a ≠ 0) →
        ((t.map fun a => 1 - C a * X).prod).leadingCoeff = (t.map fun a => -a).prod := by
      intro t ht
      rw [leadingCoeff_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      have : (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 := by rw [map_neg, C_1]; ring
      simp only [Function.comp_apply]
      rw [this, leadingCoeff_linear (neg_ne_zero.2 (ht a ha))]
    have hne : ∀ a ∈ s, a ≠ 0 := by
      intro a ha h0a
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      have : LC.natDegree ≤ Multiset.card t := by
        rw [hfac, Multiset.map_cons, Multiset.prod_cons, h0a, map_zero, zero_mul, sub_zero,
          one_mul]
        refine (natDegree_multiset_prod_le _).trans ?_
        rw [Multiset.map_map]
        refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp)
        intro x hx
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
        refine (natDegree_sub_le _ _).trans ?_
        simpa using natDegree_C_mul_X_pow_le b 1
      rw [Multiset.card_cons] at hs
      omega
    have h1 := hlead s hne
    rw [← hfac] at h1
    rw [← hprodm fun a => -a, ← h1, leadingCoeff, hLCdeg, hLC, coeff_map, htop]
    simp
  -- point counts
  have hN : ∀ n, 1 ≤ n → (Npts k F n : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n := by
    set Z : PowerSeries ℂ := PowerSeries.mk (fun n => (BeatingGV42.effCount k F n : ℂ)) with hZdef
    set NS : PowerSeries ℂ :=
      PowerSeries.mk (fun n => if n = 0 then 0 else (Npts k F n : ℂ)) with hNS
    have h1 : theta Z = NS * Z := by
      ext n
      rw [coeff_theta, PowerSeries.coeff_mul]
      have hrec := AlgebraicCurve.card_effectiveDivisors_mul_eq_sum k F n
      have hrec' : n * BeatingGV42.effCount k F n =
          ∑ r ∈ Finset.Icc 1 n, Npts k F r * BeatingGV42.effCount k F (n - r) := hrec
      have hc := congrArg (fun m : ℕ => (m : ℂ)) hrec'
      simp only [Nat.cast_mul, Nat.cast_sum] at hc
      rw [hZdef, PowerSeries.coeff_mk, hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [hNS, PowerSeries.coeff_mk, if_true, zero_mul, zero_add]
      refine Finset.sum_congr (by ext; simp) fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [if_neg (by omega)]
    have h2 : (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X) *
        (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * Z
          = (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
      have h3 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZ
      have eL : PowerSeries.map (Int.castRingHom ℂ) (L : PowerSeries ℤ) = (LC : PowerSeries ℂ) := by
        rw [hLC, Polynomial.polynomial_map_coe]
      have eZ : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : AlgebraicCurve.Divisor k F //
                0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} : ℤ))) = Z := by
        ext n
        simp [hZdef, BeatingGV42.effCount]
      have eC : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C (q : ℤ))
          = PowerSeries.C (q : ℂ) := by
        rw [PowerSeries.map_C]; simp
      rw [eL, map_mul, map_mul, map_sub, map_sub, map_mul, map_one, PowerSeries.map_X, eC, eZ] at h3
      rw [map_one, one_mul, h3, hfac]
      rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    set P1 := (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X) with hP1
    set P2 := (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) with hP2
    set Lp := (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod with hLp
    have h4 : theta Lp = (NS - geo 1 - geo (q : ℂ)) * Lp := by
      rw [← h2, theta_mul, theta_mul, h1, hP1, hP2, theta_one_sub, theta_one_sub]
      ring
    have h5 : theta Lp = - (s.map geo).sum * Lp := theta_prod s
    have hLp0 : Lp ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      rw [hLp, map_multiset_prod, Multiset.map_map, map_zero] at this
      have e1 : (s.map (PowerSeries.constantCoeff ∘ fun a => 1 - PowerSeries.C a * PowerSeries.X)).prod
          = 1 := by
        refine Multiset.prod_eq_one fun x hx => ?_
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
        simp
      rw [e1] at this
      exact one_ne_zero this
    have h6 : NS - geo 1 - geo (q : ℂ) = - (s.map geo).sum :=
      mul_right_cancel₀ hLp0 (h4.symm.trans h5)
    intro n hn
    have h7 := congrArg (PowerSeries.coeff n) h6
    have hn0 : n ≠ 0 := by omega
    rw [map_sub, map_sub, map_neg, coeff_sum_geo s n hn0] at h7
    rw [hsum fun a => a ^ n] at h7
    simp only [hNS, geo, PowerSeries.coeff_mk, if_neg hn0, one_pow] at h7
    linear_combination h7
  -- Riemann hypothesis
  set sq := Real.sqrt q with hsq
  have hsqpos : 0 < sq := Real.sqrt_pos.2 hqpos
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hqpos.le
  have hnorm : ∀ i, ‖α i‖ = sq := by
    have hle : ∀ i, ‖α i‖ ≤ sq := by
      obtain ⟨m, hm, c, hlow⟩ := AlgebraicCurve.exists_sub_le_sum_divisors_mul_card_places k F hC
      set β : Fin (2 * g) → ℂ := fun i => α i ^ (2 * m) / (q : ℂ) ^ m with hβ
      have hb : ∀ i, ‖β i‖ ≤ 1 := by
        refine norm_le_one_of_powerSum_bounded β (max c (2 * g + 1)) ((g + 1) ^ 4 + 1)
          fun j hj => ?_
        have hj0 : 0 < j := by omega
        set r := 2 * m * j with hr
        have hr0 : 0 < r := by positivity
        have hjr : j ≤ r := by
          calc j = 1 * j := (one_mul _).symm
          _ ≤ 2 * m * j := Nat.mul_le_mul_right _ (by omega)
        have hsr : sq ^ r = (q : ℝ) ^ (m * j) := by
          rw [hr, mul_assoc, pow_mul, hsq2]
        have e1 : (∑ i, β i ^ j) = (∑ i, α i ^ r) / ((sq ^ r : ℝ) : ℂ) := by
          rw [hsr, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hβ, div_pow, ← pow_mul, hr]
          push_cast
          rfl
        have e2 : (∑ i, α i ^ r) = (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ) : ℝ) : ℂ) := by
          have := hN r hr0
          push_cast
          linear_combination this
        have e3 : (∑ i, β i ^ j).re = ((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / sq ^ r := by
          rw [e1, e2, ← Complex.ofReal_div, Complex.ofReal_re]
        have hsrpos : 0 < sq ^ r := pow_pos hsqpos _
        rw [e3, abs_le, le_div_iff₀ hsrpos, div_le_iff₀ hsrpos]
        have l1 := hlow r hr0 ⟨2 * j, by rw [hr]; ring⟩
        rw [← Npts_eq, ← hq, ← hsq] at l1
        have hbig : (g + 1) ^ 4 < q ^ r := by
          calc (g + 1) ^ 4 < r := by omega
          _ < q ^ r := Nat.lt_pow_self hq1
        have u1 := AlgebraicCurve.sum_divisors_mul_card_places_lt_of_even k F hC r
          ⟨m * j, by rw [hr]; ring⟩ (by rw [← hg, ← hq]; exact hbig)
        rw [← Npts_eq, ← hq, ← hg, ← hsq] at u1
        have hc1 : c * sq ^ r ≤ max c (2 * g + 1) * sq ^ r :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsrpos.le
        have hc2 : (2 * (g : ℝ) + 1) * sq ^ r ≤ max c (2 * g + 1) * sq ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsrpos.le
        constructor
        · rw [neg_mul]; linarith
        · linarith
      intro i
      have := hb i
      simp only [hβ] at this
      rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_le_one (pow_pos hqpos _),
        ← hsq2, ← pow_mul] at this
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hsqpos.le (by omega)).1 this
    intro i0
    refine le_antisymm (hle i0) (not_lt.1 fun hlt => ?_)
    have hp : ∏ i, ‖α i‖ = ∏ _i : Fin (2 * g), sq := by
      have := congrArg norm hαprod
      rw [norm_prod, norm_pow, Complex.norm_natCast] at this
      simp only [norm_neg] at this
      rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, hsq2]
    have hpos : ∀ i, 0 < ‖α i‖ := by
      intro i
      rw [norm_pos_iff]
      intro h
      have := hαprod
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, neg_zero])] at this
      exact pow_ne_zero g (by exact_mod_cast (by omega : q ≠ 0)) this.symm
    have := Finset.prod_lt_prod (s := Finset.univ) (f := fun i => ‖α i‖) (g := fun _ => sq)
      (fun i _ => hpos i) (fun i _ => hle i) ⟨i0, Finset.mem_univ _, hlt⟩
    exact absurd hp (ne_of_lt this)
  refine ⟨{ α := α, Lc := L.coeff, hnorm := hnorm, hN := hN, hprod := ?_, hfe := ?_,
            hh := ?_, hZ := ?_ }⟩
  · intro t
    rw [← hevalsum, hprodC]
  · exact hfe
  · have h1 := AlgebraicCurve.LPolynomial_eval_one_eq_natCard_pic0 k F hC L hZ
    rw [eval_eq_sum_range, hnat] at h1
    simpa [BeatingGV42.classNumber] using h1
  · have hco : PowerSeries.mk (fun j => if j ≤ 2 * g then L.coeff j else 0) = (L : PowerSeries ℤ) := by
      ext n
      rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
      split_ifs with h
      · rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [hco]
    exact hZ

end FF

end BeatingGV42.Dev.BZ
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve Filter Topology


namespace BeatingGV42.Dev.BT

open BeatingGV42.Dev.BZ

lemma sum_weight_succ (a : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 (m + 1), (((m + 1 : ℕ) : ℝ) + 1 - r) * a r =
      ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * a r + ∑ r ∈ Finset.Icc 1 (m + 1), a r := by
  have h : ∑ r ∈ Finset.Icc 1 (m + 1), ((m : ℝ) + 1 - r) * a r
      = ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * a r := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

lemma sum_range_reflect_pow {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), f (m + 1 - j) = ∑ r ∈ Finset.Icc 1 (m + 1), f r := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_Icc_succ_top (by omega)]
    congr 1
    rw [← ih]
    exact Finset.sum_congr rfl fun j _ => by congr 1; omega

lemma normSq_geom (w : ℂ) (hw : ‖w‖ = 1) (m : ℕ) :
    Complex.normSq (∑ j ∈ Finset.range (m + 1), w ^ j) =
      ((m : ℝ) + 1) + 2 * ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * (w ^ r).re := by
  have hw1 : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Complex.normSq_add, ih, sum_weight_succ]
    have h1 : Complex.normSq (w ^ (m + 1)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow, hw]
      simp
    have h2 : ((∑ j ∈ Finset.range (m + 1), w ^ j) * (starRingEnd ℂ) (w ^ (m + 1))).re
        = ∑ r ∈ Finset.Icc 1 (m + 1), (w ^ r).re := by
      have e : (starRingEnd ℂ) ((∑ j ∈ Finset.range (m + 1), w ^ j) * (starRingEnd ℂ) (w ^ (m + 1)))
          = ∑ j ∈ Finset.range (m + 1), w ^ (m + 1 - j) := by
        rw [map_mul, Complex.conj_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : w ^ (m + 1) = w ^ j * w ^ (m + 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [this, map_pow, ← mul_assoc, ← mul_pow, mul_comm ((starRingEnd ℂ) w), hw1, one_pow,
          one_mul]
      have := congrArg Complex.re e
      rw [Complex.conj_re] at this
      rw [this, Complex.re_sum]
      exact sum_range_reflect_pow (fun r => (w ^ r).re) m
    rw [h1, h2]
    push_cast
    ring

section FF

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

/-- The finite form of the Drinfeld--Vladut inequality. -/
lemma dv_points (hC : ConstantsAreBase k F) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / Real.sqrt (Nat.card k) ^ r
      ≤ genusFF k F + ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹) := by
  obtain ⟨Z⟩ := exists_zdata k F hC
  set g := genusFF k F
  set q := Nat.card k with hq
  set s := Real.sqrt q with hs
  have hq1 : 1 < q := Finite.one_lt_card
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hspos : 0 < s := Real.sqrt_pos.2 hqpos
  have hs2 : s ^ 2 = q := Real.sq_sqrt hqpos.le
  let w : Fin (2 * g) → ℂ := fun i => Z.α i / (s : ℂ)
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i
    simp only [w, norm_div, Z.hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
    exact div_self hspos.ne'
  have hS : ∀ r, 1 ≤ r → ∑ i, (w i ^ r).re = ((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r := by
    intro r hr
    have e : (∑ i, w i ^ r) = (((((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r : ℝ)) : ℂ) := by
      have := Z.hN r hr
      have e' : (∑ i, Z.α i ^ r) = (q : ℂ) ^ r + 1 - (Npts k F r : ℂ) := by
        linear_combination this
      simp only [w, div_pow, ← Finset.sum_div, e']
      push_cast
      ring
    rw [← Complex.re_sum, e, Complex.ofReal_re]
  have hpos : 0 ≤ ∑ i, Complex.normSq (∑ j ∈ Finset.range (m + 1), w i ^ j) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hex : ∑ i, Complex.normSq (∑ j ∈ Finset.range (m + 1), w i ^ j)
      = 2 * (g : ℝ) * ((m : ℝ) + 1) + 2 * ∑ r ∈ Finset.Icc 1 m,
          ((m : ℝ) + 1 - r) * (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r) := by
    simp only [fun i => normSq_geom (w i) (hw i) m]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · rw [nsmul_eq_mul]; push_cast; ring
    · congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.mul_sum, hS r (Finset.mem_Icc.1 hr).1]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r)
      = ((m : ℝ) + 1) * (∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (s ^ r + (s ^ r)⁻¹)
        - ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsr : s ^ r ≠ 0 := (pow_pos hspos r).ne'
    have e : (q : ℝ) ^ r = s ^ r * s ^ r := by
      rw [← hs2, ← pow_mul, ← pow_add]; congr 1; omega
    rw [e]
    field_simp
  rw [hex, key] at hpos
  have h2 : 0 ≤ ((m : ℝ) + 1) * (2 * ((g : ℝ) +
      (∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (s ^ r + (s ^ r)⁻¹)
        - ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r))) := by
    nlinarith [hpos]
  have h3 := nonneg_of_mul_nonneg_right h2 hm
  linarith

/-- The same inequality in terms of the numbers of places. -/
lemma dv_places (hC : ConstantsAreBase k F) (m R K : ℕ) (h : R * K ≤ m) :
    ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * (BeatingGV42.numPlaces k F d : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / Real.sqrt (Nat.card k) ^ (d * j))
      ≤ genusFF k F + ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹) := by
  refine le_trans ?_ (dv_points k F hC m)
  set s := Real.sqrt (Nat.card k) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set wt : ℕ → ℝ := fun r => (1 - (r : ℝ) / (m + 1)) / s ^ r with hwt
  have hwt0 : ∀ r, r ≤ m → 0 ≤ wt r := by
    intro r hr
    refine div_nonneg (sub_nonneg.2 ?_) (pow_nonneg hs0 _)
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : r ≤ m + 1)
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun x => wt x.1 * ((x.2 : ℝ) * (BeatingGV42.numPlaces k F x.2 : ℝ))
  have hR : ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r
      = ∑ x ∈ (Finset.Icc 1 m).sigma (fun r => Nat.divisors r), f x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    rw [← Finset.mul_sum, Npts]
    push_cast
    simp only [hwt]
    ring
  let e : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 * p.2, p.1⟩
  have hL : ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * (BeatingGV42.numPlaces k F d : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j))
      = ∑ p ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 K, f (e p) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, e, hwt]
    ring
  have hinj : Set.InjOn e (Finset.Icc 1 R ×ˢ Finset.Icc 1 K : Finset (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ _ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc] at hab
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h1
    rw [this]
  rw [hL, hR, ← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨⟨d, j⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨hd1, hdR⟩, hj1, hjK⟩ := hp
    simp only [e, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨⟨Nat.mul_pos hd1 hj1, (Nat.mul_le_mul hdR hjK).trans h⟩, dvd_mul_right _ _, ?_⟩
    exact (Nat.mul_pos hd1 hj1).ne'
  · intro x hx _
    rw [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact mul_nonneg (hwt0 _ hx.1.2) (by positivity)

end FF

lemma tendsto_weight (s : ℝ) (d K : ℕ) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 K, 1 / s ^ (d * j))) := by
  refine tendsto_finsetSum _ fun j _ => ?_
  have h : Tendsto (fun m : ℕ => ((d * j : ℕ) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((d * j : ℕ) : ℝ)
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have := (h.const_sub 1).div_const (s ^ (d * j))
  rwa [sub_zero] at this

lemma tendsto_geo (s : ℝ) (hs : 1 < s) (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.Icc 1 K, 1 / s ^ (d * j)) atTop (𝓝 (1 / (s ^ d - 1))) := by
  have hsd : 1 < s ^ d := one_lt_pow₀ hs (by omega)
  set x := (s ^ d)⁻¹ with hx
  have hx0 : 0 ≤ x := inv_nonneg.2 (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hsd
  have h := ((hasSum_geometric_of_lt_one hx0 hx1).mul_left x).tendsto_sum_nat
  have e : x * (1 - x)⁻¹ = 1 / (s ^ d - 1) := by
    have h1 : s ^ d ≠ 0 := by positivity
    have h2 : s ^ d - 1 ≠ 0 := by linarith
    rw [hx]
    field_simp
  rw [e] at h
  refine h.congr fun K => ?_
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), pow_mul, hx, inv_pow,
      pow_succ' (s ^ d), one_div, mul_inv]

end BeatingGV42.Dev.BT

namespace BeatingGV42

open BeatingGV42.Dev.BT BeatingGV42.Dev.BZ

theorem chk_theorem_4_7 {k : Type u} [Field k] [Finite k] (Fs : ℕ → FunctionFieldOver k)
    (β : ℕ → ℝ) (hFs : IsAsympExact Fs β) (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, (r : ℝ) * β r / ((Nat.card k : ℝ) ^ ((r : ℝ) / 2) - 1) ≤ 1 := by
  obtain ⟨hg, hβ⟩ := hFs
  set s := Real.sqrt (Nat.card k) with hs
  have hq1 : 1 < Nat.card k := Finite.one_lt_card
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one]
    simpa using (by exact_mod_cast hq1 : (1 : ℝ) < Nat.card k)
  have hgR : Tendsto (fun i => (genusFF k (Fs i).carrier : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hpow : ∀ r : ℕ, (Nat.card k : ℝ) ^ ((r : ℝ) / 2) = s ^ r := by
    intro r
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp only [hpow]
  -- step 1: limit in `i`
  have step1 : ∀ m K : ℕ, R * K ≤ m →
      ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * β d *
        (∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j)) ≤ 1 := by
    intro m K hmK
    set C := ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (s ^ r + (s ^ r)⁻¹) with hC
    have h1 : Tendsto (fun i => ∑ d ∈ Finset.Icc 1 R, (d : ℝ) *
        ((numPlaces k (Fs i).carrier d : ℝ) / (genusFF k (Fs i).carrier : ℝ)) *
        (∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j))) atTop
        (𝓝 (∑ d ∈ Finset.Icc 1 R, (d : ℝ) * β d *
          (∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j)))) :=
      tendsto_finsetSum _ fun d hd =>
        ((hβ d (Finset.mem_Icc.1 hd).1).const_mul _).mul_const _
    have h2 : Tendsto (fun i => 1 + C / (genusFF k (Fs i).carrier : ℝ)) atTop (𝓝 1) := by
      have := (Tendsto.div_atTop (tendsto_const_nhds (x := C)) hgR).const_add 1
      rwa [add_zero] at this
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hgR.eventually_gt_atTop 0] with i hi
    have h := dv_places k (Fs i).carrier (Fs i).constantsAreBase m R K hmK
    rw [← hs, ← hC] at h
    have e : (1 : ℝ) + C / (genusFF k (Fs i).carrier : ℝ)
        = ((genusFF k (Fs i).carrier : ℝ) + C) / (genusFF k (Fs i).carrier : ℝ) := by
      rw [add_div, div_self hi.ne']
    rw [e, le_div_iff₀ hi, Finset.sum_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) h
    field_simp
  have step2 : ∀ K : ℕ, ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * β d *
      (∑ j ∈ Finset.Icc 1 K, 1 / s ^ (d * j)) ≤ 1 := by
    intro K
    refine le_of_tendsto (tendsto_finsetSum _ fun d _ =>
      (tendsto_weight s d K).const_mul ((d : ℝ) * β d)) ?_
    filter_upwards [eventually_ge_atTop (R * K)] with m hm
    exact step1 m K hm
  have step3 : Tendsto (fun K => ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * β d *
      (∑ j ∈ Finset.Icc 1 K, 1 / s ^ (d * j))) atTop
      (𝓝 (∑ d ∈ Finset.Icc 1 R, (d : ℝ) * β d * (1 / (s ^ d - 1)))) :=
    tendsto_finsetSum _ fun d hd =>
      (tendsto_geo s hs1 d (Finset.mem_Icc.1 hd).1).const_mul _
  have := le_of_tendsto' step3 step2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) this
  rw [mul_one_div]

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_theorem_4_7 := @BeatingGV42.chk_theorem_4_7
