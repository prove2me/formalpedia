-- Prove2me | solution 1 for APSCounting893.Main.Supplement.integral_iff_bounded_branches
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:40:11.339284+00:00
-- url     : https://prove2.me/submissions/75d2613b-8c0c-49b1-a93a-80d4269696a5

import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates
import Theorems.hex_80.hex_50.Thm_APSCounting893_Main_approximate_vanishing_iff
import Theorems.hex_1d.hex_37.Thm_APSCounting893_Main_Supplement_pointwise_iff_global

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Cert

open MvPolynomial

variable {K : Type} [Field K] {n m : ℕ}

theorem coeff_lift (F : PolynomialMap K n m) (c : generatedAlgebra F) :
    ∃ a : Polynomials K m, aeval F a = (c : Polynomials K n) := by
  have h : (c : Polynomials K n) ∈ (aeval (R := K) F).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact c.2
  exact h

theorem certificateSubstitute_rename (F : PolynomialMap K n m) (f : Polynomials K n)
    (a : Polynomials K m) :
    certificateSubstitute F f (rename Sum.inl a) = extendPolynomial (aeval F a) := by
  have h : (certificateSubstitute F f).comp (rename (R := K) Sum.inl).toRingHom
      = ((rename (R := K) Fin.castSucc).toRingHom).comp (aeval (R := K) F).toRingHom := by
    apply ringHom_ext
    · intro r; simp [certificateSubstitute]
    · intro i; simp [certificateSubstitute, extendPolynomial]
  have := congrArg (fun g => g a) h
  simpa [extendPolynomial] using this

theorem certificateSlice_rename (a : Polynomials K m) :
    certificateSlice (rename Sum.inl a) = a := by
  have h : (certificateSlice (K := K) (m := m)).comp (rename (R := K) Sum.inl).toRingHom
      = RingHom.id _ := by
    apply ringHom_ext
    · intro r; simp [certificateSlice]
    · intro i; simp [certificateSlice]
  have := congrArg (fun g => g a) h
  simpa using this

/-- the certificate built from lifts `a i` of the coefficients of a monic relation -/
noncomputable def certOf (d : ℕ) (a : ℕ → Polynomials K m) : Certificate K m :=
  ∑ i ∈ Finset.range (d + 1),
    rename Sum.inl (a i) * X (Sum.inr 0) ^ (d - i) * (1 - X (Sum.inr 1)) ^ i

theorem certOf_slice (d : ℕ) (a : ℕ → Polynomials K m) (hd : a d = 1) :
    certificateSlice (certOf d a) = 1 := by
  have hU : ∀ j : Fin 2, certificateSlice (K := K) (m := m) (X (Sum.inr j)) = 0 := by
    intro j; simp [certificateSlice]
  rw [certOf, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [map_mul, certificateSlice_rename, hd, hU]
  · intro i hi
    have : d - i ≠ 0 := by simp at hi; omega
    simp [map_mul, map_pow, hU, zero_pow this]

theorem certOf_substitute (F : PolynomialMap K n m) (f : Polynomials K n)
    (d : ℕ) (a : ℕ → Polynomials K m)
    (h : ∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i = 0) :
    certificateSubstitute F f (certOf d a) = 0 := by
  have hU : certificateSubstitute F f (X (Sum.inr 0)) = freshVariable n := by
    simp [certificateSubstitute]
  have hV : certificateSubstitute F f (1 - X (Sum.inr 1))
      = freshVariable n * extendPolynomial f := by
    simp [certificateSubstitute]
  have key : certificateSubstitute F f (certOf d a)
      = freshVariable n ^ d * extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i) := by
    have hsum : extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i)
        = ∑ i ∈ Finset.range (d + 1), extendPolynomial (aeval F (a i)) * extendPolynomial f ^ i := by
      simp only [extendPolynomial, map_sum, map_mul, map_pow]
    rw [certOf, map_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ d := by simp at hi; omega
    rw [map_mul, map_mul, map_pow, map_pow, certificateSubstitute_rename, hU, hV, mul_pow]
    have : freshVariable (K := K) n ^ d = freshVariable n ^ (d - i) * freshVariable n ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this]; ring
  rw [key, h]; simp [extendPolynomial]

theorem cert_of_integral (F : PolynomialMap K n m) (f : Polynomials K n)
    (h : IntegralOverGenerators F f) : ∃ Q : Certificate K m, GlobalCertificate F f Q := by
  obtain ⟨p, hp, hpf⟩ := h
  have hl : ∀ i : ℕ, ∃ a : Polynomials K m, aeval F a = (p.coeff i : Polynomials K n) ∧
      (i = p.natDegree → a = 1) := by
    intro i
    by_cases hi : i = p.natDegree
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [hi, Polynomial.coeff_natDegree, hp.leadingCoeff]; simp
    · obtain ⟨a, ha⟩ := coeff_lift F (p.coeff i)
      exact ⟨a, ha, fun h => absurd h hi⟩
  choose a ha ha1 using hl
  refine ⟨certOf p.natDegree a, certOf_substitute F f _ a ?_, certOf_slice _ a (ha1 _ rfl)⟩
  rw [Polynomial.eval₂_eq_sum_range] at hpf
  rw [← hpf]
  exact Finset.sum_congr rfl (fun i _ => by rw [ha i]; rfl)

/-- If `Q(F, 1/f, 0) = 0` in the fraction field and `Q(Y,0,0) = 1` then `f` is integral. -/
theorem integral_of_reciprocal (F : PolynomialMap K n m) (f : Polynomials K n) (hf : f ≠ 0)
    (Q : Certificate K m) (hs : certificateSlice Q = 1)
    (L : Type) [Field L] [Algebra (Polynomials K n) L] [IsFractionRing (Polynomials K n) L]
    (φ : Certificate K m →+* L)
    (hC : ∀ r, φ (C r) = algebraMap (Polynomials K n) L (C r))
    (hY : ∀ i, φ (X (Sum.inl i)) = algebraMap (Polynomials K n) L (F i))
    (hU : φ (X (Sum.inr 0)) = (algebraMap (Polynomials K n) L f)⁻¹)
    (hV : φ (X (Sum.inr 1)) = 0)
    (h0 : φ Q = 0) : IntegralOverGenerators F f := by
  let R := generatedAlgebra F
  have hF : ∀ i, F i ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  let c : K →+* R := algebraMap K R
  let χ : Certificate K m →+* Polynomial R :=
    eval₂Hom (Polynomial.C.comp c)
      (Sum.elim (fun i => Polynomial.C ⟨F i, hF i⟩)
        (fun j : Fin 2 => if j = 0 then Polynomial.X else 0))
  let ι : R →+* L := (algebraMap (Polynomials K n) L).comp R.val.toRingHom
  have hfL : algebraMap (Polynomials K n) L f ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  have h1 : (Polynomial.eval₂RingHom ι (algebraMap (Polynomials K n) L f)⁻¹).comp χ = φ := by
    apply ringHom_ext
    · intro r
      rw [hC]
      simp [χ, ι, c]
    · intro i
      rcases i with i | j
      · simp [χ, ι, hY]
      · fin_cases j
        · simp [χ, hU]
        · simp [χ, hV]
  have h2 : (Polynomial.evalRingHom (0 : R)).comp χ
      = (eval₂Hom c (fun i => (⟨F i, hF i⟩ : R))).comp (certificateSlice (K := K) (m := m)) := by
    apply ringHom_ext
    · intro r; simp [χ, certificateSlice]
    · intro i
      rcases i with i | j
      · simp [χ, certificateSlice]
      · fin_cases j <;> simp [χ, certificateSlice]
  have h3 : (χ Q).coeff 0 = 1 := by
    have := congrArg (fun g => g Q) h2
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, hs, map_one] at this
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact this
  have h4 : Polynomial.eval₂ ι (algebraMap (Polynomials K n) L f)⁻¹ (χ Q) = 0 := by
    have := congrArg (fun g => g Q) h1
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at this
    rw [this, h0]
  have h5 : Polynomial.eval₂ ι (algebraMap (Polynomials K n) L f) (χ Q).reverse = 0 := by
    letI : Invertible (algebraMap (Polynomials K n) L f)⁻¹ := invertibleOfNonzero (inv_ne_zero hfL)
    have := (Polynomial.eval₂_reverse_eq_zero_iff ι (algebraMap (Polynomials K n) L f)⁻¹ (χ Q)).2 h4
    simpa [invOf_eq_inv] using this
  have h6 : (χ Q).reverse.Monic := by
    have h0' : (χ Q).coeff 0 ≠ 0 := by rw [h3]; exact one_ne_zero
    have hnt : (χ Q).natTrailingDegree = 0 :=
      Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero h0')
    unfold Polynomial.Monic
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hnt, h3]
  have h7 : IsIntegral R (algebraMap (Polynomials K n) L f) := by
    refine ⟨(χ Q).reverse, h6, ?_⟩
    exact h5
  exact (isIntegral_algebraMap_iff (IsFractionRing.injective (Polynomials K n) L)).1 h7

theorem integral_of_cert (F : PolynomialMap K n m) (f : Polynomials K n)
    (Q : Certificate K m) (h : GlobalCertificate F f Q) : IntegralOverGenerators F f := by
  by_cases hf : f = 0
  · rw [hf]; exact isIntegral_zero
  obtain ⟨hsub, hs⟩ := h
  let L := FractionRing (Polynomials K n)
  let a := algebraMap (Polynomials K n) L
  let ψ : Polynomials K (n + 1) →+* L :=
    eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
  have hψext : ∀ g : Polynomials K n, ψ (extendPolynomial g) = a g := by
    intro g
    have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
      apply ringHom_ext
      · intro r; simp [ψ]
      · intro i; simp [ψ]
    exact congrArg (fun h => h g) this
  have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
  have hfL : a f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  refine integral_of_reciprocal F f hf Q hs L (ψ.comp (certificateSubstitute F f)) ?_ ?_ ?_ ?_ ?_
  · intro r
    have : certificateSubstitute F f (C r) = extendPolynomial (C r) := by
      simp [certificateSubstitute, extendPolynomial]
    rw [RingHom.comp_apply, this, hψext]
  · intro i
    have : certificateSubstitute F f (X (Sum.inl i)) = extendPolynomial (F i) := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, hψext]
  · have : certificateSubstitute F f (X (Sum.inr 0)) = freshVariable n := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, hψz]
  · have : certificateSubstitute F f (X (Sum.inr 1)) = 1 - freshVariable n * extendPolynomial f := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, map_sub, map_one, map_mul, hψz, hψext, inv_mul_cancel₀ hfL, sub_self]
  · rw [RingHom.comp_apply, hsub, map_zero]

theorem integral_iff_cert (F : PolynomialMap K n m) (f : Polynomials K n) :
    IntegralOverGenerators F f ↔ ∃ Q : Certificate K m, GlobalCertificate F f Q :=
  ⟨cert_of_integral F f, fun ⟨Q, hQ⟩ => integral_of_cert F f Q hQ⟩

end APSCounting893.Main.Supplement.Dev.Cert

namespace APSCounting893.Main.Supplement

end APSCounting893.Main.Supplement
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Branch

open MvPolynomial APSCounting893.Main

noncomputable abbrev v : AddValuation PuiseuxAmbient (WithTop ℚ) := HahnSeries.addVal ℚ ℂ

theorem v_apply (s : PuiseuxAmbient) : v s = s.orderTop := rfl

noncomputable def O : Subring PuiseuxAmbient where
  carrier := {s | 0 ≤ v s}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_setOf_eq, AddValuation.map_mul]; exact add_nonneg ha hb
  add_mem' := by
    intro a b ha hb
    exact v.map_le_add ha hb
  neg_mem' := by
    intro a ha
    rw [Set.mem_setOf_eq, AddValuation.map_neg]; exact ha

theorem v_C_nonneg (a : ℂ) : 0 ≤ v (HahnSeries.C a) := by
  rw [v_apply, HahnSeries.C_apply]
  exact_mod_cast HahnSeries.orderTop_single_le

theorem nonneg_of_monic (p : Polynomial O) (hp : p.Monic) (z : PuiseuxAmbient)
    (hz : Polynomial.eval₂ O.subtype z p = 0) : 0 ≤ v z := by
  by_contra hneg
  rw [not_le] at hneg
  have hztop : v z ≠ ⊤ := ne_top_of_lt hneg
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 hztop
  have hg0 : g < 0 := by rw [← hg] at hneg; exact_mod_cast hneg
  set d := p.natDegree with hd
  have hsum : z ^ d = -∑ i ∈ Finset.range d, (p.coeff i : PuiseuxAmbient) * z ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hd, hp.coeff_natDegree] at hz
    simp only [Subring.subtype_apply, OneMemClass.coe_one, one_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hpow : ∀ i : ℕ, v (z ^ i) = ((i • g : ℚ) : WithTop ℚ) := by
    intro i; rw [AddValuation.map_pow, ← hg]; norm_cast
  have key : (((d : ℚ) * g : ℚ) : WithTop ℚ) < v (∑ i ∈ Finset.range d, (p.coeff i : PuiseuxAmbient) * z ^ i) := by
    apply v.map_lt_sum
    · exact WithTop.coe_ne_top
    · intro i hi
      rw [AddValuation.map_mul, hpow]
      have h1 : (((d : ℚ) * g : ℚ) : WithTop ℚ) < ((i • g : ℚ) : WithTop ℚ) := by
        rw [WithTop.coe_lt_coe, nsmul_eq_mul]
        have : (i : ℚ) < d := by exact_mod_cast Finset.mem_range.1 hi
        exact mul_lt_mul_of_neg_right this hg0
      exact lt_of_lt_of_le h1 (le_add_of_nonneg_left (p.coeff i).2)
  rw [← AddValuation.map_neg, ← hsum, hpow, nsmul_eq_mul] at key
  exact lt_irrefl _ key

theorem forward {n m : ℕ} (F : PolynomialMap ℂ n m) (f : Polynomials ℂ n)
    (h : IntegralOverGenerators F f) (beta : Affine PuiseuxAmbient n)
    (hF : ∀ i, 0 ≤ (eval₂ HahnSeries.C beta (F i)).orderTop) :
    0 ≤ (eval₂ HahnSeries.C beta f).orderTop := by
  obtain ⟨p, hp, hpf⟩ := h
  let ev : Polynomials ℂ n →+* PuiseuxAmbient := eval₂Hom HahnSeries.C beta
  have hR : ∀ r : generatedAlgebra F, ev (r : Polynomials ℂ n) ∈ O := by
    intro r
    obtain ⟨a, ha⟩ := Dev.Cert.coeff_lift F r
    have hmem : ∀ b : Polynomials ℂ m, ev (aeval F b) ∈ O := by
      intro b
      induction b using MvPolynomial.induction_on with
      | C a =>
        have : ev (aeval F (C a)) = HahnSeries.C a := by
          rw [aeval_C]; simp [ev, MvPolynomial.algebraMap_eq]
        rw [this]; exact v_C_nonneg a
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul, aeval_X]; exact mul_mem hp (hF i)
    rw [← ha]; exact hmem a
  let φ : generatedAlgebra F →+* O :=
    (ev.comp (generatedAlgebra F).val.toRingHom).codRestrict O hR
  refine nonneg_of_monic (p.map φ) (hp.map φ) (ev f) ?_
  rw [Polynomial.eval₂_map]
  have hcomp : O.subtype.comp φ = ev.comp (algebraMap (generatedAlgebra F) (Polynomials ℂ n)) := rfl
  rw [hcomp, ← Polynomial.hom_eval₂, hpf, map_zero]

/- continuity of polynomial evaluation -/
theorem eval_close {k : ℕ} (x : Fin k → PuiseuxAmbient) (p : MvPolynomial (Fin k) ℂ) (δ : ℚ) :
    ∃ N : ℚ, ∀ N' ≥ N, ∀ y : Fin k → PuiseuxAmbient, (∀ i, (N' : WithTop ℚ) ≤ v (y i - x i)) →
      (δ : WithTop ℚ) ≤ v (eval₂ HahnSeries.C y p - eval₂ HahnSeries.C x p) := by
  have lb : ∀ s : PuiseuxAmbient, ∃ b : ℚ, (b : WithTop ℚ) ≤ v s := by
    intro s
    rcases eq_or_ne (v s) ⊤ with h | h
    · exact ⟨0, by rw [h]; exact le_top⟩
    · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 h
      exact ⟨g, hg.le⟩
  induction p using MvPolynomial.induction_on generalizing δ with
  | C a => exact ⟨0, fun N' _ y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N1, h1⟩ := hp δ
    obtain ⟨N2, h2⟩ := hq δ
    refine ⟨max N1 N2, fun N' hN' y hy => ?_⟩
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact v.map_le_add (h1 N' (le_trans (le_max_left _ _) hN') y hy)
      (h2 N' (le_trans (le_max_right _ _) hN') y hy)
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := lb (x i)
    obtain ⟨c, hc⟩ := lb (eval₂ HahnSeries.C x p)
    obtain ⟨N1, h1⟩ := hp (δ - min b 0)
    refine ⟨max (max N1 (δ - c)) 0, fun N' hN' y hy => ?_⟩
    have hN1 : N1 ≤ N' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN'
    have hNc : δ - c ≤ N' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN'
    have hN0 : (0:ℚ) ≤ N' := le_trans (le_max_right _ _) hN'
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]
    have e : eval₂ HahnSeries.C y p * y i - eval₂ HahnSeries.C x p * x i
        = (eval₂ HahnSeries.C y p - eval₂ HahnSeries.C x p) * y i
          + eval₂ HahnSeries.C x p * (y i - x i) := by ring
    rw [e]
    have hyi : ((min b 0 : ℚ) : WithTop ℚ) ≤ v (y i) := by
      have : y i = x i + (y i - x i) := by ring
      rw [this]
      refine v.map_le_add (le_trans ?_ hb) (le_trans ?_ (hy i))
      · exact_mod_cast min_le_left b 0
      · exact_mod_cast le_trans (min_le_right b 0) hN0
    apply v.map_le_add
    · rw [AddValuation.map_mul]
      have := add_le_add (h1 N' hN1 y hy) hyi
      rwa [← WithTop.coe_add, sub_add_cancel] at this
    · rw [AddValuation.map_mul]
      have := add_le_add hc (hy i)
      rw [← WithTop.coe_add] at this
      refine le_trans ?_ this
      exact_mod_cast (by linarith : δ ≤ c + N')

theorem isAlgebraic_of_pow_eq {A : Type} [CommRing A] [Algebra (Polynomial ℂ) A] (z : A) (e : ℕ)
    (he : 0 < e) (c : Polynomial ℂ) (h : z ^ e = algebraMap _ A c) : IsAlgebraic (Polynomial ℂ) z := by
  refine ⟨Polynomial.X ^ e - Polynomial.C c, Polynomial.X_pow_sub_C_ne_zero he _, ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h, sub_self]

theorem isAlgebraic_of_mul_pow_eq {A : Type} [CommRing A] [Algebra (Polynomial ℂ) A] (z : A) (e : ℕ)
    (he : 0 < e) (c : Polynomial ℂ) (hc : c ≠ 0) (h : algebraMap _ A c * z ^ e = 1) :
    IsAlgebraic (Polynomial ℂ) z := by
  refine ⟨Polynomial.C c * Polynomial.X ^ e - 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q e) h0
    simp [Polynomial.coeff_one, he.ne'] at this
    exact hc this
  · rw [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C, h, sub_self]

theorem isAlgebraicBranch_truncation (s : PuiseuxAmbient) (hs : IsPuiseux s) (N : ℚ) :
    ∃ s' : PuiseuxAmbient, IsAlgebraicBranch s' ∧ (N : WithTop ℚ) ≤ v (s' - s) := by
  obtain ⟨e, he, y, hy⟩ := hs
  have heq : (0:ℚ) < e := by exact_mod_cast he
  set M : ℤ := ⌈N * e⌉ with hM
  have hfin : (y.support ∩ Set.Iio M).Finite := by
    refine (Set.finite_Ico y.order M).subset ?_
    rintro k ⟨hk, hkM⟩
    exact ⟨HahnSeries.order_le_of_coeff_ne_zero hk, hkM⟩
  let S := hfin.toFinset
  let y' : HahnSeries ℤ ℂ := ∑ k ∈ S, HahnSeries.single k (y.coeff k)
  have hemb : ∀ (k : ℤ) (a : ℂ), HahnSeries.puiseuxRamEmb (K := ℂ) he (HahnSeries.single k a)
      = HahnSeries.single ((k : ℚ) / e) a := by
    intro k a
    show HahnSeries.embDomain _ (HahnSeries.single k a) = _
    rw [HahnSeries.embDomain_single]; rfl
  refine ⟨HahnSeries.puiseuxRamEmb he y', ⟨⟨e, he, y', rfl⟩, ?_⟩, ?_⟩
  · -- algebraicity
    let φ : Polynomial ℂ →+* PuiseuxAmbient :=
      Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (1 : ℚ) (1 : ℂ))
    letI : Algebra (Polynomial ℂ) PuiseuxAmbient := φ.toAlgebra
    have hX : ∀ k : ℕ, φ (Polynomial.X ^ k) = HahnSeries.single (k : ℚ) (1:ℂ) := by
      intro k
      simp [φ, HahnSeries.single_pow]
    have hC : ∀ a : ℂ, φ (Polynomial.C a) = HahnSeries.C a := by
      intro a; simp [φ]
    have halgC : ∀ a : ℂ, IsAlgebraic (Polynomial ℂ) (HahnSeries.C a : PuiseuxAmbient) := by
      intro a
      rw [← hC a]
      exact isAlgebraic_algebraMap (R := Polynomial ℂ) (A := PuiseuxAmbient) (Polynomial.C a)
    have hroot : ∀ k : ℤ, IsAlgebraic (Polynomial ℂ)
        (HahnSeries.single ((k : ℚ) / e) (1:ℂ) : PuiseuxAmbient) := by
      intro k
      have hpow : (HahnSeries.single ((k : ℚ) / e) (1:ℂ)) ^ e = HahnSeries.single (k : ℚ) (1:ℂ) := by
        rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_div_cancel₀ _ heq.ne']
      rcases Int.eq_nat_or_neg k with ⟨j, hj | hj⟩
      · refine isAlgebraic_of_pow_eq _ e he (Polynomial.X ^ j) ?_
        change _ = φ _
        rw [hpow, hX, hj, Int.cast_natCast]
      · refine isAlgebraic_of_mul_pow_eq _ e he (Polynomial.X ^ j) (pow_ne_zero _ Polynomial.X_ne_zero) ?_
        change φ _ * _ = 1
        rw [hX, hpow, HahnSeries.single_mul_single, one_mul, hj, Int.cast_neg, Int.cast_natCast,
          add_neg_cancel]
        rfl
    have : IsAlgebraic (Polynomial ℂ) (HahnSeries.puiseuxRamEmb (K := ℂ) he y') := by
      have hsum : HahnSeries.puiseuxRamEmb (K := ℂ) he y'
          = ∑ k ∈ S, HahnSeries.C (y.coeff k) * HahnSeries.single ((k : ℚ) / e) (1:ℂ) := by
        simp only [y', map_sum, hemb]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rw [hsum]
      refine Finset.sum_induction _ (IsAlgebraic (Polynomial ℂ)) (fun a b ha hb => ha.add hb)
        isAlgebraic_zero (fun k _ => (halgC _).mul (hroot k))
    obtain ⟨p, hp, hp0⟩ := this
    exact ⟨p, hp, hp0⟩
  · have hdiff : s = HahnSeries.puiseuxRamEmb he y := hy.symm
    rw [hdiff, ← map_sub, v_apply]
    apply HahnSeries.le_orderTop_iff_forall.2
    intro g hg
    by_contra hne
    have hsupp : g ∈ (HahnSeries.puiseuxRamEmb (K := ℂ) he (y' - y)).support := hne
    have hrange : g ∈ Set.range (HahnSeries.ramScale e) := by
      by_contra h
      exact hne (HahnSeries.embDomain_of_notMem_range h)
    obtain ⟨k, rfl⟩ := hrange
    apply hne
    show (HahnSeries.embDomain _ (y' - y)).coeff _ = 0
    have : (HahnSeries.embDomain ⟨⟨HahnSeries.ramScale e, HahnSeries.ramScale_injective he⟩,
        fun {a b} => HahnSeries.ramScale_le_iff he a b⟩ (y' - y)).coeff (HahnSeries.ramScale e k)
        = (y' - y).coeff k := HahnSeries.embDomain_coeff
    refine this.trans ?_
    have hkM : k < M := by
      rw [hM, Int.lt_ceil]
      have : (k : ℚ) / e < N := by
        rw [HahnSeries.ramScale_apply] at hg; exact_mod_cast hg
      rwa [div_lt_iff₀ heq] at this
    have hy'k : y'.coeff k = y.coeff k := by
      simp only [y', HahnSeries.coeff_sum, HahnSeries.coeff_single]
      refine Eq.trans (b := if k ∈ S then y.coeff k else 0) (by convert Finset.sum_ite_eq S k y.coeff) ?_
      split_ifs with h
      · rfl
      · by_contra h'
        exact h (hfin.mem_toFinset.2 ⟨Ne.symm h', hkM⟩)
    rw [HahnSeries.coeff_sub, hy'k, sub_self]

/-- shift/reindex the certificate -/
def ix (m : ℕ) : Fin m ⊕ Fin 2 → Fin (m+2) :=
  Sum.elim (fun i : Fin m => i.castAdd 2) (fun j : Fin 2 => j.natAdd m)

theorem ix_eq (m : ℕ) : ix m = finSumFinEquiv := by
  funext s; rcases s with i | j <;> rfl

theorem subst_eq {n m : ℕ} (F : PolynomialMap ℂ n m) (f : Polynomials ℂ n) (Q : Certificate ℂ m) :
    certificateSubstitute F f Q = eval₂Hom C (phiSystem F f) (rename (ix m) Q) := by
  have : certificateSubstitute F f = (eval₂Hom C (phiSystem F f)).comp (rename (R := ℂ) (ix m)).toRingHom := by
    apply ringHom_ext
    · intro r; simp [certificateSubstitute]
    · intro i
      rcases i with i | j
      · simp [certificateSubstitute, ix, phiSystem]
      · fin_cases j <;>
          simp [certificateSubstitute, ix, phiSystem, Fin.addCases_right]
  rw [this]; rfl

theorem annihilates_iff {n m : ℕ} (F : PolynomialMap ℂ n m) (f : Polynomials ℂ n) (Q : Certificate ℂ m) :
    certificateAnnihilates F f Q ↔ certificateSubstitute F f Q = 0 := by
  rw [subst_eq]
  exact RingHom.mem_ker

theorem exists_bad_point {n m : ℕ} (F : PolynomialMap ℂ n m) (f : Polynomials ℂ n)
    (h : ¬ IntegralOverGenerators F f) :
    ∃ c : Affine ℂ m, ∀ Q : Certificate ℂ m, certificateSubstitute F f Q = 0 → certificateAt c Q = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ c : Affine ℂ m, ∃ Q : Certificate ℂ m,
      certificateAnnihilates F f Q ∧ certificateAt c Q = 1 := by
    intro c
    obtain ⟨Q, hQ, hQc⟩ := hcon c
    refine ⟨C (certificateAt c Q)⁻¹ * Q, ?_, ?_⟩
    · rw [annihilates_iff, map_mul, hQ, mul_zero]
    · unfold certificateAt at hQc ⊢
      rw [map_mul, eval_C, inv_mul_cancel₀ hQc]
  obtain ⟨Q, hQ, hs⟩ := (pointwise_iff_global n m F f).1 h1
  exact h ((Dev.Cert.integral_iff_cert F f).2 ⟨Q, (annihilates_iff F f Q).1 hQ, hs⟩)

theorem backward {n m : ℕ} (F : PolynomialMap ℂ n m) (f : Polynomials ℂ n)
    (h : ∀ beta : Affine PuiseuxAmbient n, (∀ j, IsAlgebraicBranch (beta j)) →
        (∀ i, 0 ≤ (eval₂ HahnSeries.C beta (F i)).orderTop) →
        0 ≤ (eval₂ HahnSeries.C beta f).orderTop) :
    IntegralOverGenerators F f := by
  by_contra hni
  obtain ⟨c, hc⟩ := exists_bad_point F f hni
  let shift : Fin (m+2) → ℂ := fun j => Sum.elim c (fun _ : Fin 2 => 0) (finSumFinEquiv.symm j)
  let G : PolynomialMap ℂ (n+1) (m+2) := fun j => phiSystem F f j - C (shift j)
  have haps : hasAPS G := by
    rw [(APSCounting893.Main.approximate_vanishing_iff (n+1) (m+2) G).2]
    intro P hP
    let σ : MvPolynomial (Fin (m+2)) ℂ →ₐ[ℂ] Certificate ℂ m :=
      aeval (fun j => X (finSumFinEquiv.symm j) - C (shift j))
    have hQ : certificateSubstitute F f (σ P) = 0 := by
      have : (certificateSubstitute F f).comp σ.toRingHom = eval₂Hom C G := by
        apply ringHom_ext
        · intro r
          simp [σ, certificateSubstitute, MvPolynomial.algebraMap_eq]
        · intro j
          have h1 : certificateSubstitute F f (X (finSumFinEquiv.symm j)) = phiSystem F f j := by
            rw [subst_eq, rename_X, ix_eq, Equiv.apply_symm_apply, eval₂Hom_X']
          have h2 : certificateSubstitute F f (C (shift j)) = C (shift j) := by
            simp [certificateSubstitute]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ, aeval_X,
            map_sub, h1, h2, eval₂Hom_X', G]
      have := congrArg (fun g => g P) this
      exact this.trans (RingHom.mem_ker.1 hP)
    have h0 := hc _ hQ
    have heval : (eval (Sum.elim c (fun _ : Fin 2 => (0:ℂ)))).comp σ.toRingHom
        = eval (0 : Fin (m+2) → ℂ) := by
      apply ringHom_ext
      · intro r; simp [σ, MvPolynomial.algebraMap_eq]
      · intro j
        simp [σ, shift]
    have := congrArg (fun g => g P) heval
    exact this.symm.trans h0
  obtain ⟨x, hxP, hxv⟩ := (APSCounting893.Main.approximate_vanishing_iff (n+1) (m+2) G).1.2 haps
  have hclose : ∀ j : Fin (m+2), ∃ N : ℚ, ∀ N' ≥ N, ∀ y : Fin (n+1) → PuiseuxAmbient,
      (∀ i, (N' : WithTop ℚ) ≤ v (y i - x i)) →
      ((1:ℚ) : WithTop ℚ) ≤ v (eval₂ HahnSeries.C y (G j) - eval₂ HahnSeries.C x (G j)) :=
    fun j => eval_close x (G j) 1
  choose N hN using hclose
  obtain ⟨N0, hN0⟩ := (Set.finite_range N).bddAbove
  choose y hy hyx using fun i => isAlgebraicBranch_truncation (x i) (hxP i) N0
  have hG : ∀ j, 0 < v (eval₂ HahnSeries.C y (G j)) := by
    intro j
    have h1 := hN j N0 (hN0 ⟨j, rfl⟩) y hyx
    have h2 : (0 : WithTop ℚ) < v (eval₂ HahnSeries.C y (G j) - eval₂ HahnSeries.C x (G j)) :=
      lt_of_lt_of_le (by exact_mod_cast (one_pos : (0:ℚ) < 1)) h1
    have e : eval₂ HahnSeries.C y (G j) = (eval₂ HahnSeries.C y (G j) - eval₂ HahnSeries.C x (G j))
        + eval₂ HahnSeries.C x (G j) := by ring
    rw [e]
    exact v.map_lt_add h2 (hxv j)
  let beta : Affine PuiseuxAmbient n := fun j => y j.castSucc
  let u := y (Fin.last n)
  have hext : ∀ g : Polynomials ℂ n, eval₂ HahnSeries.C y (extendPolynomial g)
      = eval₂ HahnSeries.C beta g := by
    intro g
    simp only [extendPolynomial, eval₂_rename]
    rfl
  have hsubC : ∀ (p : Polynomials ℂ (n+1)) (a : ℂ),
      eval₂ HahnSeries.C y (p - C a) = eval₂ HahnSeries.C y p - HahnSeries.C a := by
    intro p a
    rw [eval₂_sub, eval₂_C]
  have hFi : ∀ i, 0 ≤ (eval₂ HahnSeries.C beta (F i)).orderTop := by
    intro i
    have h1 := hG (finSumFinEquiv (Sum.inl i))
    have e : G (finSumFinEquiv (Sum.inl i)) = extendPolynomial (F i) - C (c i) := by
      simp [G, shift, phiSystem, finSumFinEquiv_apply_left]
    rw [e, hsubC, hext] at h1
    have : eval₂ HahnSeries.C beta (F i)
        = (eval₂ HahnSeries.C beta (F i) - HahnSeries.C (c i)) + HahnSeries.C (c i) := by ring
    rw [this]
    exact v.map_le_add h1.le (v_C_nonneg _)
  have hu : 0 < v u := by
    have h1 := hG (finSumFinEquiv (Sum.inr 0))
    have e : G (finSumFinEquiv (Sum.inr 0)) = freshVariable n := by
      simp [G, shift, phiSystem, finSumFinEquiv_apply_right]
    rw [e] at h1
    simpa [freshVariable, u] using h1
  have hv : 0 < v (1 - u * eval₂ HahnSeries.C beta f) := by
    have h1 := hG (finSumFinEquiv (Sum.inr 1))
    have e : G (finSumFinEquiv (Sum.inr 1)) = 1 - freshVariable n * extendPolynomial f := by
      simp [G, shift, phiSystem, finSumFinEquiv_apply_right]
    rw [e, eval₂_sub, eval₂_one, eval₂_mul, hext] at h1
    simpa [freshVariable, u] using h1
  have hf := h beta (fun j => hy _) hFi
  have huf : 0 < v (u * eval₂ HahnSeries.C beta f) := by
    rw [AddValuation.map_mul]; exact lt_of_lt_of_le hu (le_add_of_nonneg_right hf)
  have h1 : 0 < v ((1 - u * eval₂ HahnSeries.C beta f) + u * eval₂ HahnSeries.C beta f) :=
    v.map_lt_add hv huf
  rw [sub_add_cancel, AddValuation.map_one] at h1
  exact lt_irrefl _ h1

end APSCounting893.Main.Supplement.Dev.Branch

namespace APSCounting893.Main.Supplement

theorem chk_integral_iff_bounded_branches (n m : ℕ) (F : PolynomialMap ℂ n m)
    (f : Polynomials ℂ n) :
    IntegralOverGenerators F f ↔
      ∀ beta : Affine PuiseuxAmbient n, (∀ j, IsAlgebraicBranch (beta j)) →
        (∀ i, 0 ≤ (MvPolynomial.eval₂ HahnSeries.C beta (F i)).orderTop) →
        0 ≤ (MvPolynomial.eval₂ HahnSeries.C beta f).orderTop :=
  ⟨fun h beta _ hF => Dev.Branch.forward F f h beta hF, Dev.Branch.backward F f⟩

end APSCounting893.Main.Supplement
end

theorem solution : type_of% @APSCounting893.Main.Supplement.chk_integral_iff_bounded_branches := @APSCounting893.Main.Supplement.chk_integral_iff_bounded_branches
