-- Prove2me | solution 1 for ScatCaps.LinearSets.proposition_2_7
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T17:38:00.978494+00:00
-- url     : https://prove2.me/submissions/aef5ee9e-429a-44fb-b513-02ee19ad5179

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

namespace ScatCapsAux

open Polynomial in
lemma card_fixed (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (hQ : 2 ≤ Q)
    (hdvd : Q - 1 ∣ Fintype.card E - 1) :
    (Finset.univ.filter (fun x : E => x ^ Q = x)).card = Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim : IsPrimitiveRoot (g : E) (Fintype.card E - 1) := by
    rw [← hord, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
  have hk : (Fintype.card E - 1) / (Q - 1) ≠ 0 := by
    have : 0 < Fintype.card E - 1 := by
      have := Fintype.one_lt_card (α := E); omega
    exact (Nat.div_pos (Nat.le_of_dvd this hdvd) (by omega)).ne'
  have hprim' := hprim.pow_of_dvd hk (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := E); omega)] at hprim'
  have hc := hprim'.card_nthRootsFinset
  have heq : Finset.univ.filter (fun x : E => x ^ Q = x) =
      insert 0 (nthRootsFinset (Q - 1) (1 : E)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · left; exact h0
      · right
        have : x ^ (Q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
        exact mul_right_cancel₀ h0 this
    · rintro (rfl | hx)
      · exact zero_pow (by omega)
      · rw [show Q = Q - 1 + 1 by omega, pow_succ, hx, one_mul]
  rw [heq, Finset.card_insert_of_notMem, hc]
  · omega
  · rw [mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    rw [zero_pow (by omega)]; exact zero_ne_one

lemma mem_sub (E : Type*) [Field E] (p h q d : ℕ) [ExpChar E p] (hq : q = p ^ h) (x : E) :
    x ∈ ScatCaps.LinearSets.subfieldOf E p h d ↔ x ^ q ^ d = x := by
  unfold ScatCaps.LinearSets.subfieldOf
  rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hq, ← pow_mul]
  rfl

lemma card_sub (E : Type*) [Field E] [Fintype E] (p h q d m : ℕ) [ExpChar E p] (hq : q = p ^ h)
    (hq2 : 2 ≤ q) (hd : 0 < d) (hdm : d ∣ m) (hcard : Fintype.card E = q ^ m) :
    Nat.card (ScatCaps.LinearSets.subfieldOf E p h d) = q ^ d := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_sub E p h q d hq)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply card_fixed E (q ^ d)
  · calc 2 ≤ q := hq2
      _ ≤ q ^ d := Nat.le_self_pow hd.ne' q
  · rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q hdm

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

/-- Trace from `𝔽_{q^m}` to `𝔽_q`, as a function on the ambient field. -/
def tr {E : Type*} [Field E] (q m : ℕ) (w : E) : E := ∑ j ∈ Finset.range m, w ^ q ^ j

lemma frob_add {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ)
    (x y : E) : (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k := by
  rw [hq, ← pow_mul]; exact add_pow_expChar_pow x y p (h * k)

lemma tr_add {E : Type*} [Field E] (q m : ℕ) (x y : E) (hadd : ∀ k, (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k) :
    tr q m (x + y) = tr q m x + tr q m y := by
  unfold tr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hadd j)

lemma tr_frob1 {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) :
    tr q m (w ^ q) = tr q m w := by
  unfold tr
  have e1 := Finset.sum_range_succ (fun j => w ^ q ^ j) m
  have e2 := Finset.sum_range_succ' (fun j => w ^ q ^ j) m
  simp only [pow_zero, pow_one] at e1 e2
  have : ∑ j ∈ Finset.range m, (w ^ q) ^ q ^ j = ∑ j ∈ Finset.range m, w ^ q ^ (j + 1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul, pow_succ, mul_comm]
  rw [this]
  rw [hw] at e1
  linear_combination e2.symm.trans e1

lemma frob_eq {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ) (x : E) :
    iterateFrobenius E p (h * k) x = x ^ q ^ k := by
  rw [iterateFrobenius_def, hq, ← pow_mul]

lemma tr_frob {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) (k : ℕ) :
    tr q m (w ^ q ^ k) = tr q m w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (w ^ q ^ k) ^ q ^ m = w ^ q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hw]
    rw [pow_succ, pow_mul, tr_frob1 q m _ hk, ih]

lemma tr_zero {E : Type*} [Field E] (q m : ℕ) (hq : q ≠ 0) : tr q m (0 : E) = 0 := by
  unfold tr; exact Finset.sum_eq_zero (fun j _ => zero_pow (pow_ne_zero _ hq))

open Polynomial in
lemma tr_ne {E : Type*} [Field E] [Fintype E] [DecidableEq E] (q m : ℕ) (hq2 : 2 ≤ q) (hm : 0 < m)
    (hcardK : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).card = q ^ m) :
    ∃ u : E, u ^ q ^ m = u ∧ tr q m u ≠ 0 := by
  by_contra H
  push Not at H
  set P : E[X] := ∑ j ∈ Finset.range m, X ^ q ^ j with hP
  have hc1 : P.coeff 1 = 1 := by
    rw [hP, finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [coeff_X_pow]
      have : 1 ≠ q ^ j := by
        have : q ^ 1 ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_one] at this; omega
      simp [this]
    · intro h0; exact absurd (Finset.mem_range.mpr hm) h0
  have hP0 : P ≠ 0 := by intro h0; rw [h0, coeff_zero] at hc1; exact zero_ne_one hc1
  have hdeg : P.natDegree ≤ q ^ (m - 1) := by
    rw [hP]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp at hj; omega)
  have hsub : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).val ⊆ P.roots := by
    intro z hz
    have hz' : z ^ q ^ m = z := by simpa using hz
    rw [mem_roots hP0, IsRoot.def]
    have := H z hz'
    unfold ScatCapsAux.tr at this
    rw [hP, eval_finsetSum]
    simpa using this
  have := card_le_degree_of_subset_roots hsub
  rw [hcardK] at this
  have hlt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Abstract adjoint argument. -/
lemma dir {E : Type*} [Field E] (K : Subfield E) [Finite K] (t : E → E) (T S : E → E)
    (hT : ∀ x ∈ K, T x ∈ K) (hTsub : ∀ x ∈ K, ∀ y ∈ K, T (x - y) = T x - T y)
    (hid : ∀ x ∈ K, ∀ y ∈ K, t (T x * y) = t (x * S y)) (ht0 : t 0 = 0)
    (hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0)
    (hinj : ∀ x ∈ K, T x = 0 → x = 0) : ∀ y ∈ K, S y = 0 → y = 0 := by
  intro y hy hSy
  by_contra hy0
  obtain ⟨w, hw, htw⟩ := hnd y hy hy0
  let g : K → K := fun x => ⟨T x, hT x x.2⟩
  have hg : Function.Injective g := by
    intro x x' hxx
    have : T x = T x' := congrArg Subtype.val hxx
    have h0 : T (x - x') = 0 := by rw [hTsub x x.2 x' x'.2, this, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (hinj _ (sub_mem x.2 x'.2) h0))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hg) ⟨w, hw⟩
  have hTx : T x = w := congrArg Subtype.val hx
  apply htw
  rw [← hTx, hid x x.2 y hy, hSy, mul_zero, ht0]

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

lemma sub_le (E : Type*) [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (d : ℕ) (x : E)
    (hx : x ∈ subfieldOf E p h 1) : x ∈ subfieldOf E p h d := by
  rw [mem_sub E p h q 1 hq, pow_one] at hx
  rw [mem_sub E p h q d hq]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_mul, ih, hx]

/-- The core of Proposition 2.1, reusable. -/
lemma core (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (f : E → E)
    (hf : IsLinearOn (subfieldOf E p h 1) (subfieldOf E p h (3 * n)) f)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    ∀ x ∈ subfieldOf E p h (3 * n), x ≠ 0 → f x + x * ω ≠ 0 := by
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs
  intro x hx hx0 he
  apply hω.2
  have hwx : ω = -(f x) / x := by field_simp; linear_combination he
  have hw3 : ω ∈ subfieldOf E p h (3 * n) := by
    rw [hwx]; exact div_mem (neg_mem (hf.2.1 x hx)) hx
  have h2 := (mem_sub E p h q _ hq ω).mp hω.1
  have h3 := (mem_sub E p h q _ hq ω).mp hw3
  rw [mem_sub E p h q _ hq]
  rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul, h2] at h3
  exact h3

end ScatCapsAux

open ScatCaps.LinearSets

theorem ScatCapsAux.prop21 (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (f : E → E)
    (hf : IsLinearOn (subfieldOf E p h 1) (subfieldOf E p h (3 * n)) f)
    (ω : E) (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) (3 * n) ∧
    (IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
        (sec2Set (subfieldOf E p h (3 * n)) f ω) ↔
      quotientSet (subfieldOf E p h (3 * n)) f ω ∩
          (subfieldOf E p h (2 * n) : Set E) =
        (subfieldOf E p h 1 : Set E)) := by
  classical
  have hne := ScatCapsAux.core E p h q n hs f hf ω hω
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  obtain ⟨hf0, hfF, hfadd, hfsmul⟩ := hf
  have hsub : ∀ x y : E, x ∈ subfieldOf E p h (3 * n) → y ∈ subfieldOf E p h (3 * n) →
      f (x - y) = f x - f y := by
    intro x y hx hy
    have := hfadd (x - y) y (sub_mem hx hy) hy
    rw [sub_add_cancel] at this; rw [this]; ring
  have hinj : ∀ x y : E, x ∈ subfieldOf E p h (3 * n) → y ∈ subfieldOf E p h (3 * n) →
      f x + x * ω = f y + y * ω → x = y := by
    intro x y hx hy he
    by_contra hxy
    apply hne (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy)
    rw [hsub x y hx hy]; linear_combination he
  refine ⟨⟨⟨0, zero_mem _, by rw [hf0]; ring⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, by rw [hfadd x y hx hy]; ring⟩
  · rintro a u ⟨x, hx, rfl⟩
    refine ⟨(a : E) * x, mul_mem (ScatCapsAux.sub_le E p h q hq _ _ a.2) hx, ?_⟩
    rw [smul_eq_mul, hfsmul a x hx]; ring
  · -- rank
    unfold HasRank
    rw [ScatCapsAux.card_sub E p h q 1 (6 * n) hq hq2 one_pos (one_dvd _) hcard, pow_one]
    have : Nat.card (sec2Set (subfieldOf E p h (3 * n)) f ω) =
        Nat.card (subfieldOf E p h (3 * n)) := by
      symm
      apply Nat.card_congr
      refine Equiv.ofBijective (fun x => ⟨f x + x * ω, x, x.2, rfl⟩) ⟨?_, ?_⟩
      · intro x y hxy
        exact Subtype.ext (hinj x y x.2 y.2 (congrArg Subtype.val hxy))
      · rintro ⟨u, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [this, ScatCapsAux.card_sub E p h q (3 * n) (6 * n) hq hq2 (by omega)
      ⟨2, by ring⟩ hcard, pow_mul]
  · constructor
    · intro hsc
      ext z
      simp only [Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨x, y, hx, hy, hy0, rfl⟩, hz⟩
        have hd := hne y hy hy0
        apply hsc (f y + y * ω) ⟨y, hy, rfl⟩ hd ⟨_, hz⟩
        refine ⟨x, hx, ?_⟩
        simp only [smul_eq_mul]
        exact div_mul_cancel₀ _ hd
      · intro hz
        have h1 : (1 : E) ∈ subfieldOf E p h (3 * n) := one_mem _
        have hd := hne 1 h1 one_ne_zero
        refine ⟨⟨z, 1, ScatCapsAux.sub_le E p h q hq _ _ hz, h1, one_ne_zero, ?_⟩,
          ScatCapsAux.sub_le E p h q hq _ _ hz⟩
        have := hfsmul ⟨z, hz⟩ 1 h1
        simp only [mul_one] at this
        rw [this, eq_div_iff hd]; ring
    · intro hQ u hu hu0 c hcu
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨x, hx, hx'⟩ := hcu
      have hy0 : y ≠ 0 := by rintro rfl; apply hu0; rw [hf0]; ring
      have hd := hne y hy hy0
      have hcz : (c : E) ∈ quotientSet (subfieldOf E p h (3 * n)) f ω ∩
          (subfieldOf E p h (2 * n) : Set E) := by
        refine ⟨⟨x, y, hx, hy, hy0, ?_⟩, c.2⟩
        rw [← hx', smul_eq_mul, mul_div_cancel_right₀ _ hd]
      rw [hQ] at hcz
      exact hcz

namespace ScatCapsAux
open ScatCaps.LinearSets

lemma key {E : Type*} [Field E] (K : Subfield E) [Finite K] (t : E → E)
    (tsub : ∀ u v : E, t (u - v) = t u - t v) (t0 : t 0 = 0)
    (hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0)
    (T S : E → E) (hTK : ∀ x ∈ K, T x ∈ K) (hTsub : ∀ x y : E, T (x - y) = T x - T y)
    (hTS : ∀ x ∈ K, ∀ y ∈ K, t (T x * y) = t (x * S y)) :
    ∀ z ∈ K, ∀ x ∈ K, x ≠ 0 → S x = z * x → ∃ y ∈ K, y ≠ 0 ∧ T y = z * y := by
  intro z hz x hx hx0 hSx
  by_contra H
  push Not at H
  have := ScatCapsAux.dir K t (fun u => T u - z * u) (fun u => S u - z * u)
    (fun u hu => sub_mem (hTK u hu) (mul_mem hz hu))
    (fun u hu v hv => by rw [hTsub]; ring)
    (fun u hu v hv => by
      rw [show (T u - z * u) * v = T u * v - z * u * v by ring,
        show u * (S v - z * v) = u * S v - z * u * v by ring, tsub, tsub, hTS u hu v hv])
    t0 hnd
    (fun u hu hTu => by
      by_contra hu0; exact H u hu hu0 (sub_eq_zero.mp hTu))
    x hx (by rw [hSx, sub_self])
  exact hx0 this

lemma sq_inj {E : Type*} [Field E] (h2 : (2 : E) = 0) (u v : E) (h : u ^ 2 = v ^ 2) : u = v := by
  have : (u - v) ^ 2 = 0 := by linear_combination h + (v ^ 2 - u * v) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

end ScatCapsAux

open ScatCaps.LinearSets

theorem solution (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (i : ℕ) (hi : 1 ≤ i ∧ 2 * n + i ≤ 3 * n - 1)
    (hgi : Nat.gcd i (2 * n) = 1)
    (a b : E) (ha : a ∈ subfieldOf E p h (3 * n) ∧ a ≠ 0)
    (hb : b ∈ subfieldOf E p h (3 * n) ∧ b ≠ 0)
    (ω A B : E)
    (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n)
    (hA : A ∈ subfieldOf E p h n) (hB : B ∈ subfieldOf E p h n)
    (hA0 : A ≠ 0) (hω2 : ω ^ 2 = A + B * ω)
    (havoid : ∀ x : E, x ∈ subfieldOf E p h (3 * n) → x ≠ 0 →
      binom q n i a b x / x ∉ subfieldOf E p h n) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (binom q n i a b) ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) (binom q n i a b) ω) (3 * n) ∧
    IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
      (sec2Set (subfieldOf E p h (3 * n)) (binom q n i a b) ω) := by
  classical
  have hs' := hs
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs'
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  set K := subfieldOf E p h (3 * n) with hK
  have hmK : ∀ u, u ∈ K ↔ u ^ q ^ (3 * n) = u := ScatCapsAux.mem_sub E p h q (3 * n) hq
  have hm2 : ∀ u, u ∈ subfieldOf E p h (2 * n) ↔ u ^ q ^ (2 * n) = u :=
    ScatCapsAux.mem_sub E p h q (2 * n) hq
  have hm1 : ∀ u, u ∈ subfieldOf E p h n ↔ u ^ q ^ n = u := ScatCapsAux.mem_sub E p h q n hq
  have hm0 : ∀ u, u ∈ subfieldOf E p h 1 ↔ u ^ q = u := by
    intro u; rw [ScatCapsAux.mem_sub E p h q 1 hq, pow_one]
  have hfix : ∀ (w : E) (e : ℕ), w ^ e = w → ∀ v, w ^ e ^ v = w := by
    intro w e hw v; induction v with
    | zero => simp
    | succ v ih => rw [pow_succ, pow_mul, ih, hw]
  set φ1 := iterateFrobenius E p (h * n) with hφ1
  set φ2 := iterateFrobenius E p (h * (2 * n)) with hφ2
  set ψ := iterateFrobenius E p (h * i) with hψ
  set ψi := iterateFrobenius E p (h * (3 * n - i)) with hψi
  have d1 : ∀ u, φ1 u = u ^ q ^ n := ScatCapsAux.frob_eq p h q hq n
  have d2 : ∀ u, φ2 u = u ^ q ^ (2 * n) := ScatCapsAux.frob_eq p h q hq (2 * n)
  have dψ : ∀ u, ψ u = u ^ q ^ i := ScatCapsAux.frob_eq p h q hq i
  have dψi : ∀ u, ψi u = u ^ q ^ (3 * n - i) := ScatCapsAux.frob_eq p h q hq (3 * n - i)
  have r11 : ∀ u, φ1 (φ1 u) = φ2 u := by
    intro u; rw [d1, d1, d2, ← pow_mul, ← pow_add, two_mul]
  have r12 : ∀ u ∈ K, φ1 (φ2 u) = u := by
    intro u hu; rw [d1, d2, ← pow_mul, ← pow_add, show 2 * n + n = 3 * n by ring, (hmK u).mp hu]
  have r21 : ∀ u ∈ K, φ2 (φ1 u) = u := by
    intro u hu; rw [d1, d2, ← pow_mul, ← pow_add, show n + 2 * n = 3 * n by ring, (hmK u).mp hu]
  have r22 : ∀ u ∈ K, φ2 (φ2 u) = φ1 u := by
    intro u hu
    rw [d2, d2, d1, ← pow_mul, ← pow_add, show 2 * n + 2 * n = 3 * n + n by ring, pow_add,
      pow_mul, (hmK u).mp hu]
  have cψ : ∀ u, φ2 (ψ u) = ψ (φ2 u) := by
    intro u; rw [d2, dψ, dψ, d2, ← pow_mul, ← pow_mul, mul_comm]
  have cψ1 : ∀ u, φ1 (ψ u) = ψ (φ1 u) := by
    intro u; rw [d1, dψ, dψ, d1, ← pow_mul, ← pow_mul, mul_comm]
  have cψi1 : ∀ u, φ1 (ψi u) = ψi (φ1 u) := by
    intro u; rw [d1, dψi, dψi, d1, ← pow_mul, ← pow_mul, mul_comm]
  have rψ : ∀ u ∈ K, ψi (ψ u) = u := by
    intro u hu; rw [dψi, dψ, ← pow_mul, ← pow_add, show i + (3 * n - i) = 3 * n by omega,
      (hmK u).mp hu]
  have φ1K : ∀ u ∈ K, φ1 u ∈ K := fun u hu => by rw [d1]; exact pow_mem hu _
  have φ2K : ∀ u ∈ K, φ2 u ∈ K := fun u hu => by rw [d2]; exact pow_mem hu _
  have ψK : ∀ u ∈ K, ψ u ∈ K := fun u hu => by rw [dψ]; exact pow_mem hu _
  have ψiK : ∀ u ∈ K, ψi u ∈ K := fun u hu => by rw [dψi]; exact pow_mem hu _
  have F1K : ∀ u, u ∈ subfieldOf E p h n → u ∈ K := by
    intro u hu; rw [hm1] at hu; rw [hmK, show 3 * n = n + n + n by ring, pow_add, pow_add,
      pow_mul, pow_mul, hu, hu, hu]
  set f := binom q n i a b with hfdef
  have hf : ∀ u, f u = a * ψ u + b * ψ (φ2 u) := fun u => by
    rw [hfdef, binom, dψ, dψ, d2, ← pow_mul, ← pow_add]
  have fK : ∀ u ∈ K, f u ∈ K := fun u hu => by
    rw [hf]; exact add_mem (mul_mem ha.1 (ψK u hu)) (mul_mem hb.1 (ψK _ (φ2K u hu)))
  have hlin : IsLinearOn (subfieldOf E p h 1) K f := by
    refine ⟨by rw [hf]; simp, fK,
      fun x y _ _ => by rw [hf, hf, hf, map_add, map_add, map_add]; ring, fun c x _ => ?_⟩
    have hc : ψ c = c := by rw [dψ]; exact hfix _ q ((hm0 c).mp c.2) i
    have hc2 : φ2 c = c := by rw [d2]; exact hfix _ q ((hm0 c).mp c.2) (2 * n)
    rw [hf, hf, map_mul, map_mul, hc2, map_mul, hc]; ring
  have hR := ScatCapsAux.core E p h q n hs f hlin ω hω
  have P := ScatCapsAux.prop21 E p h q n hs f hlin ω hω
  have hφ2f : ∀ u ∈ K, φ2 (f u) = φ2 a * ψ (φ2 u) + φ2 b * ψ (φ1 u) := by
    intro u hu; rw [hf, map_add, map_mul, map_mul, cψ, cψ, r22 u hu]
  -- ω data
  have hωf : φ2 ω = ω := by rw [d2]; exact (hm2 ω).mp hω.1
  have hω0 : ω ≠ 0 := by
    intro h0; apply hω.2; rw [h0]; exact zero_mem _
  clear hA hB hA0 hω2 A B
  set B := ω + φ1 ω with hB
  set A := -(ω * φ1 ω) with hA
  have hωq : ω ^ 2 = B * ω + A := by rw [hB, hA]; ring
  have hA1 : φ1 A = A := by rw [hA, map_neg, map_mul, r11, hωf]; ring
  have hB1 : φ1 B = B := by rw [hB, map_add, r11, hωf]; ring
  have hAK : A ∈ K := F1K A ((hm1 A).mpr (by rw [← d1]; exact hA1))
  have hBK : B ∈ K := F1K B ((hm1 B).mpr (by rw [← d1]; exact hB1))
  have hA2 : φ2 A = A := by rw [← r11, hA1, hA1]
  have hA0 : A ≠ 0 := by
    rw [hA]; exact neg_ne_zero.mpr (mul_ne_zero hω0 (by rw [d1]; exact pow_ne_zero _ hω0))
  have indep : ∀ u v : E, u ∈ K → v ∈ K → u + v * ω = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv huv
    by_cases hv0 : v = 0
    · subst hv0; simp at huv; exact ⟨huv, rfl⟩
    · exfalso; apply hω.2
      have hwK : ω ∈ K := by
        have : ω = -u / v := by field_simp; linear_combination huv
        rw [this]; exact div_mem (neg_mem hu) hv
      rw [hm1]
      have h3 := (hmK ω).mp hwK
      rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul, (hm2 ω).mp hω.1] at h3
      exact h3
  -- trace machinery
  set t : E → E := ScatCapsAux.tr q (3 * n) with ht
  have tadd : ∀ u v : E, t (u + v) = t u + t v := fun u v =>
    ScatCapsAux.tr_add q (3 * n) u v (fun k => ScatCapsAux.frob_add p h q hq k u v)
  have tsub : ∀ u v : E, t (u - v) = t u - t v := by
    intro u v
    have := tadd (u - v) v
    rw [sub_add_cancel] at this
    linear_combination -this
  have t0 : t 0 = 0 := ScatCapsAux.tr_zero q (3 * n) (by omega)
  have tfrob : ∀ w ∈ K, ∀ k, t (w ^ q ^ k) = t w := fun w hw k =>
    ScatCapsAux.tr_frob q (3 * n) w ((hmK w).mp hw) k
  have hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0 := by
    intro y hy hy0
    have hck : (Finset.univ.filter (fun x : E => x ^ q ^ (3 * n) = x)).card = q ^ (3 * n) := by
      have := ScatCapsAux.card_fixed E (q ^ (3 * n))
        (le_trans hq2 (Nat.le_self_pow (by omega) q))
        (by rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q ⟨2, by ring⟩)
      exact this
    obtain ⟨u, hu, htu⟩ := ScatCapsAux.tr_ne q (3 * n) hq2 (by omega) hck
    refine ⟨u / y, div_mem ((hmK u).mpr hu) hy, ?_⟩
    rwa [div_mul_cancel₀ _ hy0]
  have hfsub : ∀ u v : E, f (u - v) = f u - f v := by
    intro u v; rw [hf, hf, hf, map_sub, map_sub, map_sub]; ring
  set fb : E → E := fun v => ψi a * ψi v + ψi (φ1 b) * ψi (φ1 v) with hfb
  have hadj : ∀ u ∈ K, ∀ v ∈ K, t (f u * v) = t (u * fb v) := by
    intro u hu v hv
    rw [hf, show (a * ψ u + b * ψ (φ2 u)) * v = a * ψ u * v + b * ψ (φ2 u) * v by ring,
      show u * fb v = ψi a * u * ψi v + ψi (φ1 b) * u * ψi (φ1 v) by rw [hfb]; ring,
      tadd, tadd]
    have m1 : a * ψ u * v ∈ K := mul_mem (mul_mem ha.1 (ψK u hu)) hv
    have m2 : b * ψ (φ2 u) * v ∈ K := mul_mem (mul_mem hb.1 (ψK _ (φ2K u hu))) hv
    congr 1
    · rw [← tfrob _ m1 (3 * n - i), ← dψi, map_mul, map_mul, rψ u hu]
    · rw [← tfrob _ m2 (3 * n - i), ← dψi, map_mul, map_mul, rψ _ (φ2K u hu)]
      have m3 : ψi b * φ2 u * ψi v ∈ K :=
        mul_mem (mul_mem (ψiK b hb.1) (φ2K u hu)) (ψiK v hv)
      rw [← tfrob _ m3 n, ← d1, map_mul, map_mul, r12 u hu, cψi1, cψi1]
  -- main claim
  have claim : ∀ x y z : E, x ∈ K → y ∈ K → y ≠ 0 → z ∈ subfieldOf E p h (2 * n) →
      f x + x * ω = z * (f y + y * ω) → z ∈ subfieldOf E p h 1 := by
    intro x y z hx hy hy0 hz hP
    have hRy := hR y hy hy0
    have e : φ2 (f x + x * ω) * (f y + y * ω) = (f x + x * ω) * φ2 (f y + y * ω) := by
      rw [hP, map_mul, show φ2 z = z by rw [d2]; exact (hm2 z).mp hz]; ring
    rw [map_add, map_mul, hωf, map_add, map_mul, hωf] at e
    have e' : (φ2 (f x) * f y + A * (φ2 x * y) - (f x * φ2 (f y) + A * (x * φ2 y))) +
        (φ2 (f x) * y + φ2 x * f y + B * (φ2 x * y) - (f x * φ2 y + x * φ2 (f y) + B * (x * φ2 y))) * ω
        = 0 := by
      linear_combination e + (φ2 x * y - x * φ2 y) * hωq
    obtain ⟨e5, e6⟩ := indep _ _
      (sub_mem (add_mem (mul_mem (φ2K _ (fK x hx)) (fK y hy)) (mul_mem hAK (mul_mem (φ2K x hx) hy)))
        (add_mem (mul_mem (fK x hx) (φ2K _ (fK y hy))) (mul_mem hAK (mul_mem hx (φ2K y hy)))))
      (sub_mem (add_mem (add_mem (mul_mem (φ2K _ (fK x hx)) hy) (mul_mem (φ2K x hx) (fK y hy)))
          (mul_mem hBK (mul_mem (φ2K x hx) hy)))
        (add_mem (add_mem (mul_mem (fK x hx) (φ2K y hy)) (mul_mem hx (φ2K _ (fK y hy))))
          (mul_mem hBK (mul_mem hx (φ2K y hy))))) e'
    have e5' := sub_eq_zero.mp e5
    have e6' := sub_eq_zero.mp e6
    set s := x * φ2 y - y * φ2 x with hs
    have sK : s ∈ K := sub_mem (mul_mem hx (φ2K y hy)) (mul_mem hy (φ2K x hx))
    have hs0 : s = 0 := by
      by_contra hsn
      have hψs : ψ s = ψ x * ψ (φ2 y) - ψ y * ψ (φ2 x) := by
        rw [hs, map_sub, map_mul, map_mul]
      have hψs1 : ψ (φ1 s) = ψ (φ1 x) * ψ y - ψ (φ1 y) * ψ x := by
        rw [hs, map_sub, map_mul, map_mul, r12 y hy, r12 x hx, map_sub, map_mul, map_mul]
      have hψs2 : ψ (φ2 s) = ψ (φ2 x) * ψ (φ1 y) - ψ (φ2 y) * ψ (φ1 x) := by
        rw [hs, map_sub, map_mul, map_mul, r22 y hy, r22 x hx, map_sub, map_mul, map_mul]
      rw [hφ2f x hx, hφ2f y hy, hf x, hf y] at e5'
      have G0 : a * φ2 a * ψ s - a * φ2 b * ψ (φ1 s) + b * φ2 b * ψ (φ2 s) + A * s = 0 := by
        rw [hψs, hψs1, hψs2, hs]; linear_combination -e5'
      have G1 := congrArg φ1 G0
      simp only [map_add, map_sub, map_mul, map_zero, cψ1, r11, r12 s sK, r12 b hb.1,
        r12 a ha.1, hA1] at G1
      have E17 : (a * φ1 a * φ2 a + b * φ1 b * φ2 b) * ψ s + A * φ1 a * s +
          A * φ2 b * φ1 s = 0 := by
        linear_combination φ1 a * G0 + φ2 b * G1
      have E17' := congrArg φ2 E17
      simp only [map_add, map_mul, map_zero, cψ, r21 s sK, r22 b hb.1, r21 a ha.1, r21 b hb.1,
        r22 a ha.1, hA2] at E17'
      set L := a * φ1 a * φ2 a + b * φ1 b * φ2 b with hL
      have hL1 : φ1 L = L := by
        rw [hL, map_add, map_mul, map_mul, map_mul, map_mul, r11, r11, r12 a ha.1, r12 b hb.1]
        ring
      have hL2 : φ2 L = L := by rw [← r11, hL1, hL1]
      have LK : L ∈ K := F1K L ((hm1 L).mpr (by rw [← d1]; exact hL1))
      set z0 := φ2 s with hz0
      have z0K : z0 ∈ K := φ2K s sK
      have z00 : z0 ≠ 0 := by rw [hz0, d2]; exact pow_ne_zero _ hsn
      have hz1 : φ1 z0 = s := r12 s sK
      have E18 : a * z0 + φ1 b * φ1 z0 = -(L / A) * ψ z0 := by
        rw [hz1, hL]
        field_simp
        linear_combination E17'
      set c := -ψi (L / A) with hc
      have cK : c ∈ K := neg_mem (ψiK _ (div_mem LK hAK))
      have hc1 : φ1 c = c := by
        rw [hc, map_neg, cψi1, map_div₀, hL1, hA1]
      have hfbc : fb z0 = c * z0 := by
        have := congrArg ψi E18
        rw [map_add, map_mul, map_mul, map_mul, rψ z0 z0K, map_neg] at this
        rw [hfb, hc]
        simp only
        rw [this]
      have : Finite K := inferInstance
      obtain ⟨x', hx', hx'0, hfx'⟩ := ScatCapsAux.key K t tsub t0 hnd f fb fK hfsub hadj c cK
        z0 z0K z00 hfbc
      apply havoid x' hx' hx'0
      rw [hfx', mul_div_assoc, div_self hx'0, mul_one, hm1, ← d1]
      exact hc1
    -- s = 0
    have hy2 : φ2 y ≠ 0 := by rw [d2]; exact pow_ne_zero _ hy0
    set α := x / y with hα
    have αK : α ∈ K := div_mem hx hy
    have hα2 : φ2 α = α := by
      rw [hα, map_div₀, div_eq_div_iff hy2 hy0]
      have := sub_eq_zero.mp hs0; linear_combination -this
    have hα1 : φ1 α = α := by have := r12 α αK; rwa [hα2] at this
    have hxα : x = α * y := by rw [hα]; field_simp
    have hfx : f x = ψ α * f y := by rw [hf, hf, hxα, map_mul, map_mul, hα2, map_mul]; ring
    have hψα2 : φ2 (ψ α) = ψ α := by rw [cψ, hα2]
    have hFx : φ2 (f x) = ψ α * φ2 (f y) := by rw [hfx, map_mul, hψα2]
    have hx2 : φ2 x = α * φ2 y := by rw [hxα, map_mul, hα2]
    rw [hFx, hx2, hfx, hxα] at e6'
    have key6 : (ψ α - α) * (φ2 (f y) * y - f y * φ2 y) = 0 := by linear_combination e6'
    have hψαα : ψ α = α := by
      by_contra hne
      have hfixy : φ2 (f y) * y = f y * φ2 y := by
        have := (mul_eq_zero.mp key6).resolve_left (sub_ne_zero.mpr hne)
        exact sub_eq_zero.mp this
      apply havoid y hy hy0
      have hβK : f y / y ∈ K := div_mem (fK y hy) hy
      have hβ2 : φ2 (f y / y) = f y / y := by
        rw [map_div₀, div_eq_div_iff hy2 hy0]; linear_combination hfixy
      rw [hm1, ← d1]
      have := r12 _ hβK
      rwa [hβ2] at this
    -- α ∈ F_q
    have hαq : α ^ q = α := by
      have hcop : Nat.Coprime i n :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_left n 2) hgi
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
      have hαi : α ^ q ^ i = α := by rw [← dψ]; exact hψαα
      have hαn : α ^ q ^ n = α := by rw [← d1]; exact hα1
      have e1 : α ^ (q ^ i) ^ u = α := hfix α _ hαi u
      have e2 : α ^ (q ^ n) ^ (i * u / n) = α := hfix α _ hαn _
      have hdiv := Nat.div_add_mod (i * u) n
      rw [hu] at hdiv
      rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, pow_mul] at e1
      rw [e2] at e1
      exact e1
    rw [hm0]
    have hzα : z = α := by
      apply mul_right_cancel₀ hRy
      rw [← hP, hfx, hψαα, hxα]; ring
    rw [hzα, hαq]
  refine ⟨P.1, P.2.1, P.2.2.mpr ?_⟩
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, y, hx, hy, hy0, rfl⟩, hz⟩
    exact claim x y _ hx hy hy0 hz (div_mul_cancel₀ _ (hR y hy hy0)).symm
  · intro hz
    have h1 : (1 : E) ∈ K := one_mem _
    have hd := hR 1 h1 one_ne_zero
    refine ⟨⟨z, 1, ScatCapsAux.sub_le E p h q hq _ _ hz, h1, one_ne_zero, ?_⟩,
      ScatCapsAux.sub_le E p h q hq _ _ hz⟩
    have := hlin.2.2.2 ⟨z, hz⟩ 1 h1
    simp only [mul_one] at this
    rw [this, eq_div_iff hd]; ring
