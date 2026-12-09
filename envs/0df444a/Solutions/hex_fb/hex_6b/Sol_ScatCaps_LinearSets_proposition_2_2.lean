-- Prove2me | solution 1 for ScatCaps.LinearSets.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T17:08:22.710613+00:00
-- url     : https://prove2.me/submissions/e6a339b0-5ab8-4fd3-8d30-43b321e1beac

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

open ScatCaps.LinearSets

theorem solution (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (f : E → E)
    (hf : IsLinearOn (subfieldOf E p h 1) (subfieldOf E p h (3 * n)) f)
    (ω A B : E)
    (hω : ω ∈ subfieldOf E p h (2 * n) ∧ ω ∉ subfieldOf E p h n)
    (hA : A ∈ subfieldOf E p h n) (hB : B ∈ subfieldOf E p h n)
    (hA0 : A ≠ 0) (hω2 : ω ^ 2 = A + B * ω) :
    IsFqSubspace (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) ∧
    HasRank (subfieldOf E p h 1)
      (sec2Set (subfieldOf E p h (3 * n)) f ω) (3 * n) ∧
    (IsScattered (subfieldOf E p h 1) (subfieldOf E p h (2 * n))
      (sec2Set (subfieldOf E p h (3 * n)) f ω) ↔
      ∀ x y : E, x ∈ subfieldOf E p h (3 * n) →
        y ∈ subfieldOf E p h (3 * n) → x ≠ 0 → y ≠ 0 →
        (f x) ^ (q ^ (2 * n)) * f y - (f y) ^ (q ^ (2 * n)) * f x =
          (x * y ^ (q ^ (2 * n)) - y * x ^ (q ^ (2 * n))) * A →
        (f x) ^ (q ^ (2 * n)) * y + f y * x ^ (q ^ (2 * n)) -
          (f y) ^ (q ^ (2 * n)) * x - f x * y ^ (q ^ (2 * n)) =
          (x * y ^ (q ^ (2 * n)) - y * x ^ (q ^ (2 * n))) * B →
        (f x + x * ω) / (f y + y * ω) ∈ subfieldOf E p h 1 ∧
          (f x + x * ω) / (f y + y * ω) ≠ 0) := by
  classical
  have hs' := hs
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs'
  set K := subfieldOf E p h (3 * n) with hK
  have hmK : ∀ u, u ∈ K ↔ u ^ q ^ (3 * n) = u := ScatCapsAux.mem_sub E p h q (3 * n) hq
  have hm2 : ∀ u, u ∈ subfieldOf E p h (2 * n) ↔ u ^ q ^ (2 * n) = u :=
    ScatCapsAux.mem_sub E p h q (2 * n) hq
  have hm1 : ∀ u, u ∈ subfieldOf E p h n ↔ u ^ q ^ n = u := ScatCapsAux.mem_sub E p h q n hq
  have F1K : ∀ u, u ∈ subfieldOf E p h n → u ∈ K := by
    intro u hu; rw [hm1] at hu; rw [hmK, show 3 * n = n + n + n by ring, pow_add, pow_add,
      pow_mul, pow_mul, hu, hu, hu]
  set φ2 := iterateFrobenius E p (h * (2 * n)) with hφ2
  have d2 : ∀ u, φ2 u = u ^ q ^ (2 * n) := ScatCapsAux.frob_eq p h q hq (2 * n)
  have φ2K : ∀ u ∈ K, φ2 u ∈ K := fun u hu => by rw [d2]; exact pow_mem hu _
  have fK := hf.2.1
  have hAK := F1K A hA
  have hBK := F1K B hB
  have hω2' : φ2 ω = ω := by rw [d2]; exact (hm2 ω).mp hω.1
  have hR := ScatCapsAux.core E p h q n hs f hf ω hω
  have P := ScatCapsAux.prop21 E p h q n hs f hf ω hω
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
  -- the identity P₂ R - P R₂ = (eq5) + (eq6) ω
  have expand : ∀ x y : E, φ2 (f x + x * ω) * (f y + y * ω) - (f x + x * ω) * φ2 (f y + y * ω) =
      ((φ2 (f x) * f y - φ2 (f y) * f x) - (x * φ2 y - y * φ2 x) * A) +
      ((φ2 (f x) * y + f y * φ2 x - φ2 (f y) * x - f x * φ2 y) - (x * φ2 y - y * φ2 x) * B) * ω := by
    intro x y
    rw [map_add, map_mul, hω2', map_add, map_mul, hω2']
    linear_combination (φ2 x * y - x * φ2 y) * hω2
  refine ⟨P.1, P.2.1, ?_⟩
  constructor
  · intro hsc x y hx hy hx0 hy0 e5 e6
    rw [← d2, ← d2, ← d2, ← d2] at e5 e6
    have hRy := hR y hy hy0
    have hPx := hR x hx hx0
    have heq : φ2 (f x + x * ω) * (f y + y * ω) = (f x + x * ω) * φ2 (f y + y * ω) := by
      have := expand x y
      rw [sub_eq_zero.mpr e5, sub_eq_zero.mpr e6, zero_mul, add_zero] at this
      exact sub_eq_zero.mp this
    have hR2 : φ2 (f y + y * ω) ≠ 0 := by rw [d2]; exact pow_ne_zero _ hRy
    set z := (f x + x * ω) / (f y + y * ω) with hz
    have hz2 : z ∈ subfieldOf E p h (2 * n) := by
      rw [hm2, ← d2, hz, map_div₀, div_eq_div_iff hR2 hRy]
      linear_combination heq
    refine ⟨hsc (f y + y * ω) ⟨y, hy, rfl⟩ hRy ⟨z, hz2⟩ ⟨x, hx, ?_⟩, div_ne_zero hPx hRy⟩
    simp only [smul_eq_mul]; rw [hz]; exact div_mul_cancel₀ _ hRy
  · intro hcrit u hu hu0 c hcu
    obtain ⟨y, hy, rfl⟩ := hu
    obtain ⟨x, hx, hx'⟩ := hcu
    simp only [smul_eq_mul] at hx'
    have hy0 : y ≠ 0 := by rintro rfl; apply hu0; rw [hf.1]; ring
    by_cases hx0 : x = 0
    · subst hx0
      rw [hf.1, zero_mul, add_zero] at hx'
      have : (c : E) = 0 := (mul_eq_zero.mp hx').resolve_right hu0
      rw [this]; exact zero_mem _
    have hc2 : φ2 c = c := by rw [d2]; exact (hm2 c).mp c.2
    have heq : φ2 (f x + x * ω) * (f y + y * ω) = (f x + x * ω) * φ2 (f y + y * ω) := by
      rw [← hx', map_mul, hc2]; ring
    have hzero := expand x y
    rw [sub_eq_zero.mpr heq] at hzero
    obtain ⟨e5, e6⟩ := indep _ _
      (sub_mem (sub_mem (mul_mem (φ2K _ (fK x hx)) (fK y hy)) (mul_mem (φ2K _ (fK y hy)) (fK x hx)))
        (mul_mem (sub_mem (mul_mem hx (φ2K y hy)) (mul_mem hy (φ2K x hx))) hAK))
      (sub_mem (sub_mem (sub_mem (add_mem (mul_mem (φ2K _ (fK x hx)) hy) (mul_mem (fK y hy) (φ2K x hx)))
          (mul_mem (φ2K _ (fK y hy)) hx)) (mul_mem (fK x hx) (φ2K y hy)))
        (mul_mem (sub_mem (mul_mem hx (φ2K y hy)) (mul_mem hy (φ2K x hx))) hBK)) hzero.symm
    have := hcrit x y hx hy hx0 hy0 (by rw [← d2, ← d2, ← d2, ← d2]; exact sub_eq_zero.mp e5)
      (by rw [← d2, ← d2, ← d2, ← d2]; exact sub_eq_zero.mp e6)
    rw [← hx', mul_div_cancel_right₀ _ (hR y hy hy0)] at this
    exact this.1
