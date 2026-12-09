-- Prove2me | solution 1 for KedlayaUmans.Multimodular.theorem_4_4_polynomials_coincide
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:06:06.892423+00:00
-- url     : https://prove2.me/submissions/6dd91fb9-9d74-49d0-affa-e4d2747c9240

import Mathlib
import Definitions.hex_14.hex_1e.Def_KedlayaUmans_Multimodular_Algorithm
import Definitions.hex_3d.hex_00.Def_KedlayaUmans_Multimodular_ExtensionRing

namespace KUSol44
open Polynomial KedlayaUmans.Multimodular

def NN (q : ℤ[X]) : Prop := ∀ j, 0 ≤ q.coeff j

lemma NN_add {a b : ℤ[X]} (ha : NN a) (hb : NN b) : NN (a + b) := fun j => by
  rw [coeff_add]; exact add_nonneg (ha j) (hb j)

lemma NN_mul {a b : ℤ[X]} (ha : NN a) (hb : NN b) : NN (a * b) := fun j => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (ha _) (hb _)

lemma NN_one : NN (1 : ℤ[X]) := fun j => by rw [coeff_one]; split_ifs <;> norm_num

lemma NN_pow {a : ℤ[X]} (ha : NN a) (n : ℕ) : NN (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact NN_one
  | succ k ih => rw [pow_succ]; exact NN_mul ih ha

lemma NN_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (hf : ∀ i ∈ s, NN (f i)) :
    NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact NN_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact NN_mul (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma NN_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (hf : ∀ i ∈ s, NN (f i)) :
    NN (∑ i ∈ s, f i) := fun j => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun i hi => hf i hi j

lemma eval_one_nonneg {a : ℤ[X]} (ha : NN a) : 0 ≤ a.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_nonneg fun i _ => by rw [one_pow, mul_one]; exact ha i

lemma coeff_le_eval_one {a : ℤ[X]} (ha : NN a) (j : ℕ) : a.coeff j ≤ a.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  by_cases hj : j ∈ a.support
  · have := Finset.single_le_sum (f := fun i => a.coeff i * 1 ^ i)
      (fun i _ => by rw [one_pow, mul_one]; exact ha i) hj
    simpa using this
  · rw [notMem_support_iff.mp hj]
    exact Finset.sum_nonneg fun i _ => by rw [one_pow, mul_one]; exact ha i

lemma coeff_liftZPoly {r : ℕ} (p : (ZMod r)[X]) (j : ℕ) :
    (liftZPoly p).coeff j = (((p.coeff j).val : ℕ) : ℤ) := by
  unfold liftZPoly
  rw [finsetSum_coeff]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · rw [coeff_monomial]; simp
    · intro b _ hb; rw [coeff_monomial]; simp [hb]
    · intro h; exact absurd hj h
  · rw [notMem_support_iff.mp hj]
    simp only [ZMod.val_zero, Nat.cast_zero]
    exact Finset.sum_eq_zero fun i hi => by
      rw [coeff_monomial]; split_ifs with h
      · subst h; exact absurd hi hj
      · rfl

lemma NN_liftZPoly {r : ℕ} (p : (ZMod r)[X]) : NN (liftZPoly p) := fun j => by
  rw [coeff_liftZPoly]; positivity

lemma natDegree_liftZPoly {r : ℕ} (p : (ZMod r)[X]) : (liftZPoly p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_liftZPoly, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj)]
  simp

lemma eval_one_liftZPoly {r e : ℕ} [NeZero r] (p : (ZMod r)[X]) (hp : p.natDegree < e) :
    (liftZPoly p).eval 1 ≤ ((e * (r - 1) : ℕ) : ℤ) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  rw [eval_eq_sum_range' (n := e) (lt_of_le_of_lt (natDegree_liftZPoly p) hp)]
  calc ∑ i ∈ Finset.range e, (liftZPoly p).coeff i * 1 ^ i
      ≤ ∑ _i ∈ Finset.range e, ((r - 1 : ℕ) : ℤ) := by
        apply Finset.sum_le_sum; intro i _
        rw [one_pow, mul_one, coeff_liftZPoly]
        have := ZMod.val_lt (p.coeff i)
        exact_mod_cast (by omega : (p.coeff i).val ≤ r - 1)
    _ = ((e * (r - 1) : ℕ) : ℤ) := by simp

lemma liftElt_facts {r : ℕ} [NeZero r] {E : (ZMod r)[X]} (hE : E.Monic) (he : 1 ≤ E.natDegree)
    (x : AdjoinRoot E) :
    NN (liftElt hE x) ∧ (liftElt hE x).natDegree ≤ E.natDegree - 1 ∧
      (liftElt hE x).eval 1 ≤ ((E.natDegree * (r - 1) : ℕ) : ℤ) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  have hE1 : E ≠ 1 := by
    intro h1; rw [h1, natDegree_one] at he; omega
  have hlt := natDegree_modByMonic_lt q hE hE1
  unfold liftElt
  rw [AdjoinRoot.modByMonicHom_mk]
  refine ⟨NN_liftZPoly _, ?_, eval_one_liftZPoly _ hlt⟩
  have := natDegree_liftZPoly (q %ₘ E)
  omega

lemma eval_liftPolyExt {r m : ℕ} {E : (ZMod r)[X]} (hE : E.Monic)
    (f : MvPolynomial (Fin m) (AdjoinRoot E)) (x : Fin m → ℤ[X]) :
    MvPolynomial.eval x (liftPolyExt hE f) =
      ∑ s ∈ f.support, liftElt hE (f.coeff s) * ∏ i, x i ^ s i := by
  unfold liftPolyExt
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  intro i; simp

lemma card_support_le {m d : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ d - 1) : f.support.card ≤ d ^ m := by
  have hinj : Set.InjOn (fun s : Fin m →₀ ℕ => (fun i => (⟨min (s i) (d - 1), by omega⟩ : Fin d)))
      (f.support : Set (Fin m →₀ ℕ)) := by
    intro s hs t ht hst
    have hsi : ∀ i, s i ≤ d - 1 := fun i =>
      le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp hs)) (hf i)
    have hti : ∀ i, t i ≤ d - 1 := fun i =>
      le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp ht)) (hf i)
    ext i
    have := congrArg (fun g => (g i : ℕ)) hst
    simp only at this
    rw [min_eq_left (hsi i), min_eq_left (hti i)] at this
    exact this
  have := Finset.card_le_card_of_injOn _ (fun s _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end KUSol44

open KedlayaUmans.Multimodular Polynomial in
theorem KUSol44.coeff_bound {r m : ℕ} [NeZero r] (d : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (E : (ZMod r)[X]) (hE : E.Monic) (he : 1 ≤ E.natDegree)
    (f : MvPolynomial (Fin m) (AdjoinRoot E)) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (α : Fin m → AdjoinRoot E) :
    (MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f)).natDegree ≤
        digitDegree d m E.natDegree ∧
      ∀ j : ℕ, 0 ≤ (MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f)).coeff j ∧
        (MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f)).coeff j ≤
          ((bigM d m E.natDegree r : ℕ) : ℤ) - 1 := by
  set e := E.natDegree with he_def
  set B : ℕ := e * (r - 1) with hB
  have hα := fun i => KUSol44.liftElt_facts hE he (α i)
  have hc := fun s => KUSol44.liftElt_facts hE he (f.coeff s)
  have hsi : ∀ s ∈ f.support, ∀ i, s i ≤ d - 1 := fun s hs i =>
    le_trans (MvPolynomial.monomial_le_degreeOf i hs) (hf i)
  rw [KUSol44.eval_liftPolyExt]
  have hNN : KUSol44.NN (∑ s ∈ f.support, liftElt hE (f.coeff s) *
      ∏ i, liftPointExt hE α i ^ s i) := by
    apply KUSol44.NN_sum; intro s _
    apply KUSol44.NN_mul (hc s).1
    apply KUSol44.NN_prod; intro i _
    exact KUSol44.NN_pow (hα i).1 _
  refine ⟨?_, fun j => ⟨hNN j, ?_⟩⟩
  · -- degree
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    refine le_trans natDegree_mul_le ?_
    have hprod : (∏ i, liftPointExt hE α i ^ s i).natDegree ≤ m * ((d - 1) * (e - 1)) := by
      refine le_trans (natDegree_prod_le _ _) ?_
      calc ∑ i, (liftPointExt hE α i ^ s i).natDegree ≤ ∑ _i : Fin m, (d - 1) * (e - 1) := by
            apply Finset.sum_le_sum; intro i _
            exact le_trans natDegree_pow_le (Nat.mul_le_mul (hsi s hs i) (hα i).2.1)
        _ = m * ((d - 1) * (e - 1)) := by simp
    have h1 := (hc s).2.1
    unfold digitDegree
    calc (liftElt hE (f.coeff s)).natDegree + (∏ i, liftPointExt hE α i ^ s i).natDegree
        ≤ (e - 1) + m * ((d - 1) * (e - 1)) := Nat.add_le_add h1 hprod
      _ ≤ (e - 1) * d * m := by
        obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
        rw [hb]; simp only [Nat.add_sub_cancel]; ring_nf; nlinarith
  · -- coefficient bound via eval at 1
    refine le_trans (KUSol44.coeff_le_eval_one hNN j) ?_
    rw [eval_finsetSum]
    have hterm : ∀ s ∈ f.support,
        (liftElt hE (f.coeff s) * ∏ i, liftPointExt hE α i ^ s i).eval 1 ≤
          ((B ^ ((d - 1) * m + 1) : ℕ) : ℤ) := by
      intro s hs
      rw [eval_mul, eval_prod]
      have hc1 := (hc s).2.2
      have hc0 := KUSol44.eval_one_nonneg (hc s).1
      have hP0 : 0 ≤ ∏ i, (liftPointExt hE α i ^ s i).eval 1 :=
        Finset.prod_nonneg fun i _ => by rw [eval_pow]; exact pow_nonneg (KUSol44.eval_one_nonneg (hα i).1) _
      rcases Nat.eq_zero_or_pos B with hB0 | hB0
      · have : (liftElt hE (f.coeff s)).eval 1 = 0 := by
          rw [← hB, hB0] at hc1; push_cast at hc1; omega
        rw [this, zero_mul]; positivity
      have hprod : ∏ i, (liftPointExt hE α i ^ s i).eval 1 ≤ ∏ _i : Fin m, (B : ℤ) ^ (d - 1) := by
        apply Finset.prod_le_prod
        · intro i _; rw [eval_pow]; exact pow_nonneg (KUSol44.eval_one_nonneg (hα i).1) _
        · intro i _
          rw [eval_pow]
          calc ((liftPointExt hE α i).eval 1) ^ s i ≤ (B : ℤ) ^ s i :=
                pow_le_pow_left₀ (KUSol44.eval_one_nonneg (hα i).1) (by rw [hB]; exact (hα i).2.2) _
            _ ≤ (B : ℤ) ^ (d - 1) := pow_le_pow_right₀ (by exact_mod_cast hB0) (hsi s hs i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hprod
      calc (liftElt hE (f.coeff s)).eval 1 * ∏ i, (liftPointExt hE α i ^ s i).eval 1
          ≤ (B : ℤ) * (B : ℤ) ^ ((d - 1) * m) :=
            mul_le_mul (by rw [hB]; exact hc1) hprod hP0 (by positivity)
        _ = ((B ^ ((d - 1) * m + 1) : ℕ) : ℤ) := by push_cast; ring
    have hcard := KUSol44.card_support_le hd f hf
    calc ∑ s ∈ f.support, (liftElt hE (f.coeff s) * ∏ i, liftPointExt hE α i ^ s i).eval 1
        ≤ ∑ _s ∈ f.support, ((B ^ ((d - 1) * m + 1) : ℕ) : ℤ) := Finset.sum_le_sum hterm
      _ = (f.support.card : ℤ) * ((B ^ ((d - 1) * m + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d ^ m : ℕ) : ℤ) * ((B ^ ((d - 1) * m + 1) : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ((bigM d m e r : ℕ) : ℤ) - 1 := by
          unfold bigM; rw [hB]; push_cast; ring

namespace KUSol44D

lemma lowsum_lt (M : ℕ) (c : ℕ → ℕ) (hc : ∀ j, c j < M) (k : ℕ) :
    ∑ j ∈ Finset.range k, c j * M ^ j < M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hc k
    nlinarith [Nat.zero_le (M ^ k)]

lemma digit_extract (M : ℕ) (c : ℕ → ℕ) (hc : ∀ j, c j < M) (K k : ℕ) (hk : k < K) :
    (∑ j ∈ Finset.range K, c j * M ^ j) / M ^ k % M = c k := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hc 0)
  obtain ⟨t, rfl⟩ : ∃ t, K = k + 1 + t := ⟨K - k - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hsplit : ∑ j ∈ Finset.range t, c (k + 1 + j) * M ^ (k + 1 + j) =
      M ^ k * (M * ∑ j ∈ Finset.range t, c (k + 1 + j) * M ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_succ]; ring
  rw [hsplit]
  have hlow := lowsum_lt M c hc k
  have : ∑ x ∈ Finset.range k, c x * M ^ x + c k * M ^ k +
      M ^ k * (M * ∑ j ∈ Finset.range t, c (k + 1 + j) * M ^ j) =
      ∑ x ∈ Finset.range k, c x * M ^ x +
        M ^ k * (c k + M * ∑ j ∈ Finset.range t, c (k + 1 + j) * M ^ j) := by ring
  rw [this, Nat.add_mul_div_left _ _ (pow_pos hM k), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k)]

end KUSol44D

namespace KUSol44P
open Polynomial KedlayaUmans.Multimodular

lemma map_liftZPoly {r : ℕ} [NeZero r] (p : (ZMod r)[X]) :
    (liftZPoly p).map (Int.castRingHom (ZMod r)) = p := by
  ext j
  rw [coeff_map, KUSol44.coeff_liftZPoly]
  simp

lemma phi_liftElt {r : ℕ} [NeZero r] {E : (ZMod r)[X]} (hE : E.Monic) (x : AdjoinRoot E) :
    AdjoinRoot.mk E ((liftElt hE x).map (Int.castRingHom (ZMod r))) = x := by
  unfold liftElt
  rw [map_liftZPoly]
  exact AdjoinRoot.mk_leftInverse hE x

end KUSol44P

open KedlayaUmans.Multimodular Polynomial in
theorem solution {r m : ℕ} [NeZero r] (d : ℕ) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (E : (ZMod r)[X]) (hE : E.Monic) (he : 1 ≤ E.natDegree)
    (f : MvPolynomial (Fin m) (AdjoinRoot E)) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (α : Fin m → AdjoinRoot E) :
    digitPoly (bigM d m E.natDegree r) (digitDegree d m E.natDegree)
        (MvPolynomial.eval
          (fun i => evalAtM (bigM d m E.natDegree r) (rPrime d m E.natDegree r)
            (liftPointExt hE α i))
          (MvPolynomial.map (evalAtM (bigM d m E.natDegree r) (rPrime d m E.natDegree r))
            (liftPolyExt hE f))).val =
        MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f) ∧
      AdjoinRoot.mk E ((MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f)).map
        (Int.castRingHom (ZMod r))) = MvPolynomial.eval α f := by
  set Q := MvPolynomial.eval (liftPointExt hE α) (liftPolyExt hE f) with hQ
  set M := bigM d m E.natDegree r with hMdef
  set D := digitDegree d m E.natDegree with hD
  set r' := rPrime d m E.natDegree r with hr'
  obtain ⟨hdeg, hcoef⟩ := KUSol44.coeff_bound d hd hm E hE he f hf α
  rw [← hQ] at hdeg hcoef
  have hM : 1 ≤ M := by rw [hMdef]; unfold bigM; omega
  constructor
  · -- digits
    have hβ : MvPolynomial.eval (fun i => evalAtM M r' (liftPointExt hE α i))
        (MvPolynomial.map (evalAtM M r') (liftPolyExt hE f)) = evalAtM M r' Q := by
      rw [hQ, MvPolynomial.map_eval]; rfl
    rw [hβ]
    set c : ℕ → ℕ := fun j => (Q.coeff j).toNat with hc
    have hcM : ∀ j, c j < M := by
      intro j; have := hcoef j; simp only [hc]; omega
    have hcQ : ∀ j, ((c j : ℕ) : ℤ) = Q.coeff j := by
      intro j; simp only [hc]; exact Int.toNat_of_nonneg (hcoef j).1
    have hQsum : Q = ∑ j ∈ Finset.range (D + 1), C (Q.coeff j) * X ^ j :=
      as_sum_range_C_mul_X_pow' (p := Q) (by omega)
    set n : ℕ := ∑ j ∈ Finset.range (D + 1), c j * M ^ j with hn
    have hQM : Q.eval (M : ℤ) = (n : ℤ) := by
      conv_lhs => rw [hQsum]
      rw [eval_finsetSum, hn]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, hcQ]
    have hnlt : n < r' := by
      rw [hr']; unfold rPrime; rw [← hMdef, ← hD]
      exact KUSol44D.lowsum_lt M c hcM (D + 1)
    have hr'pos : 0 < r' := lt_of_le_of_lt (Nat.zero_le _) hnlt
    have : NeZero r' := ⟨hr'pos.ne'⟩
    have hval : (evalAtM M r' Q).val = n := by
      have h1 : evalAtM M r' Q = ((n : ℕ) : ZMod r') := by
        unfold evalAtM
        rw [coe_eval₂RingHom]
        have : ((M : ℕ) : ZMod r') = Int.castRingHom (ZMod r') (M : ℤ) := by simp
        rw [this, eval₂_at_apply, hQM]; simp
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hnlt]
    rw [hval]
    unfold digitPoly
    conv_rhs => rw [hQsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hn, KUSol44D.digit_extract M c hcM (D + 1) j (Finset.mem_range.mp hj), hcQ]
  · -- reduction mod r and E
    set φ : ℤ[X] →+* AdjoinRoot E := (AdjoinRoot.mk E).comp (mapRingHom (Int.castRingHom (ZMod r)))
      with hφ
    have h1 : AdjoinRoot.mk E (Q.map (Int.castRingHom (ZMod r))) = φ Q := rfl
    rw [h1, hQ, MvPolynomial.map_eval]
    have hpt : φ ∘ liftPointExt hE α = α := by
      funext i; exact KUSol44P.phi_liftElt hE (α i)
    have hpoly : MvPolynomial.map φ (liftPolyExt hE f) = f := by
      unfold liftPolyExt
      rw [map_sum]
      conv_rhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.map_monomial]
      congr 1
      exact KUSol44P.phi_liftElt hE (f.coeff s)
    rw [hpt, hpoly]
