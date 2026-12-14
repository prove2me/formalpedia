-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.corollary_2_27
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:13:35.12962+00:00
-- url     : https://prove2.me/submissions/f08e4a30-fb09-4469-93e6-4447addc66a1

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_07.hex_68.Def_SparseLowFactors_BoundedDeg_Sylvester
import Definitions.hex_c6.hex_53.Def_SparseLowFactors_BoundedDeg_PowerSeriesRoots

open Polynomial

open SparseLowFactors.BoundedDeg

namespace P2M_f7f05836


open Polynomial

section Hensel

variable {σ L : Type*} [Field L]

/-- `φ` has order at least `N`. -/
def J (N : ℕ) (φ : MvPowerSeries σ L) : Prop := (N : ℕ∞) ≤ φ.order

lemma J_add {N : ℕ} {a b : MvPowerSeries σ L} (ha : J N a) (hb : J N b) : J N (a + b) :=
  le_trans (le_min ha hb) MvPowerSeries.min_order_le_add

lemma J_neg {N : ℕ} {a : MvPowerSeries σ L} (ha : J N a) : J N (-a) := by
  unfold J; rwa [MvPowerSeries.order_neg]

lemma J_sub {N : ℕ} {a b : MvPowerSeries σ L} (ha : J N a) (hb : J N b) : J N (a - b) := by
  rw [sub_eq_add_neg]; exact J_add ha (J_neg hb)

lemma J_mul {N M : ℕ} {a b : MvPowerSeries σ L} (ha : J N a) (hb : J M b) : J (N + M) (a * b) := by
  unfold J at *
  calc ((N + M : ℕ) : ℕ∞) = (N : ℕ∞) + (M : ℕ∞) := by push_cast; rfl
    _ ≤ a.order + b.order := add_le_add ha hb
    _ ≤ (a * b).order := MvPowerSeries.le_order_mul

lemma J_zero_any (a : MvPowerSeries σ L) : J 0 a := by
  unfold J; simp

lemma J_mul_left {N : ℕ} (a : MvPowerSeries σ L) {b : MvPowerSeries σ L} (hb : J N b) :
    J N (a * b) := by
  have := J_mul (J_zero_any a) hb
  rwa [zero_add] at this

lemma J_mul_right {N : ℕ} {a : MvPowerSeries σ L} (ha : J N a) (b : MvPowerSeries σ L) :
    J N (a * b) := by
  rw [mul_comm]; exact J_mul_left b ha

lemma J_mono {N M : ℕ} (h : M ≤ N) {a : MvPowerSeries σ L} (ha : J N a) : J M a :=
  le_trans (by exact_mod_cast h) ha

lemma J_zero (N : ℕ) : J N (0 : MvPowerSeries σ L) := by
  unfold J; simp

lemma coeff_eq_zero_of_J {N : ℕ} {a : MvPowerSeries σ L} (ha : J N a) {d : σ →₀ ℕ}
    (hd : d.degree < N) : MvPowerSeries.coeff d a = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) ha)

/-- Hensel's lemma (simple root) in a multivariate power series ring over a field. -/
theorem hensel (P : Polynomial (MvPowerSeries σ L)) (Φ₀ : MvPowerSeries σ L)
    (h0 : MvPowerSeries.constantCoeff (P.eval Φ₀) = 0)
    (h1 : MvPowerSeries.constantCoeff (P.derivative.eval Φ₀) ≠ 0) :
    ∃ Φ : MvPowerSeries σ L, P.eval Φ = 0 ∧
      MvPowerSeries.constantCoeff Φ = MvPowerSeries.constantCoeff Φ₀ := by
  classical
  set u := P.derivative.eval Φ₀ with hu_def
  have hu : IsUnit u := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h1)
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  let seq : ℕ → MvPowerSeries σ L := fun k => Nat.rec Φ₀ (fun _ Φ => Φ - P.eval Φ * v) k
  have seq_zero : seq 0 = Φ₀ := rfl
  have seq_succ : ∀ k, seq (k + 1) = seq k - P.eval (seq k) * v := fun k => rfl
  have key : ∀ k, J 1 (seq k - Φ₀) ∧ J (k + 1) (P.eval (seq k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [seq_zero, sub_self]; exact J_zero 1, ?_⟩
      rw [seq_zero]
      unfold J
      simpa using (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero).mpr h0
    | succ k ih =>
      obtain ⟨ihb, iha⟩ := ih
      set x := seq k with hx
      set δ := -(P.eval x * v) with hδ
      have hδJ : J (k + 1) δ := J_neg (J_mul_right iha v)
      have hx1 : seq (k + 1) = x + δ := by rw [seq_succ, hδ, sub_eq_add_neg]
      constructor
      · rw [hx1]
        have : x + δ - Φ₀ = (x - Φ₀) + δ := by ring
        rw [this]
        exact J_add ihb (J_mono (by omega) hδJ)
      · obtain ⟨c, hc⟩ := Polynomial.binomExpansion P x δ
        rw [hx1, hc]
        obtain ⟨z, hz⟩ := Polynomial.evalSubFactor P.derivative x Φ₀
        have hder : P.derivative.eval x = u + z * (x - Φ₀) := by rw [hu_def, ← hz]; ring
        have e1 : P.eval x + P.derivative.eval x * δ = -(P.eval x * v * (z * (x - Φ₀))) := by
          rw [hder, hδ]
          linear_combination (-(P.eval x)) * huv
        rw [e1]
        apply J_add
        · apply J_neg
          have := J_mul (J_mul_right iha v) (J_mul_left z ihb)
          exact this
        · apply J_mul_left
          rw [pow_two]
          exact J_mono (by omega) (J_mul hδJ hδJ)
  have hstep : ∀ k, J (k + 1) (seq (k + 1) - seq k) := by
    intro k
    rw [seq_succ, sub_sub_cancel_left]
    exact J_neg (J_mul_right (key k).2 v)
  have hcauchy : ∀ i j, i ≤ j → J (i + 1) (seq j - seq i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact J_zero _
    | succ j hij ih =>
      have : seq (j + 1) - seq i = (seq (j + 1) - seq j) + (seq j - seq i) := by ring
      rw [this]
      exact J_add (J_mono (by omega) (hstep j)) ih
  let Φ : MvPowerSeries σ L := fun d => MvPowerSeries.coeff d (seq d.degree)
  have hΦcoeff : ∀ d, MvPowerSeries.coeff d Φ = MvPowerSeries.coeff d (seq d.degree) :=
    fun d => rfl
  have hΦk : ∀ k, J k (Φ - seq k) := by
    intro k
    apply MvPowerSeries.le_order
    intro d hd
    have hdk : d.degree < k := by exact_mod_cast hd
    rw [map_sub, hΦcoeff]
    have h2 := coeff_eq_zero_of_J (hcauchy d.degree k hdk.le) (d := d) (by omega)
    rw [map_sub] at h2
    rw [sub_eq_zero] at h2 ⊢
    exact h2.symm
  refine ⟨Φ, ?_, ?_⟩
  · ext d
    obtain ⟨z, hz⟩ := Polynomial.evalSubFactor P Φ (seq (d.degree + 1))
    have e : P.eval Φ = P.eval (seq (d.degree + 1)) + z * (Φ - seq (d.degree + 1)) := by
      rw [← hz]; ring
    rw [e, map_zero]
    refine coeff_eq_zero_of_J (N := d.degree + 1) (d := d) ?_ (by omega)
    exact J_add (J_mono (by omega) (key (d.degree + 1)).2) (J_mul_left z (hΦk (d.degree + 1)))
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΦcoeff]
    simp [seq_zero]

end Hensel



lemma sum_rev_eval {K : Type*} [CommRing K] (N : ℕ) (r : K[X]) (hr : r.natDegree < N) (β : K) :
    ∑ i : Fin N, β ^ (N - 1 - (i : ℕ)) * r.coeff (N - 1 - (i : ℕ)) = r.eval β := by
  rw [eval_eq_sum_range' hr, ← Fin.sum_univ_eq_sum_range (fun e => r.coeff e * β ^ e)]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [show N - (i + 1) = N - 1 - i by omega, mul_comm]

lemma syl_col_left {K : Type*} [CommRing K] (p q : K[X]) (m n' : ℕ) (hp : p.natDegree ≤ m)
    (i j : Fin (m + n')) (hj : (j : ℕ) < n') :
    syl p q m n' i j = (X ^ (n' - 1 - j) * p).coeff (m + n' - 1 - i) := by
  have hi := i.isLt
  simp only [syl, Matrix.of_apply, if_pos hj]
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · congr 1; omega
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt]; omega
  · rfl

lemma syl_col_right {K : Type*} [CommRing K] (p q : K[X]) (m n' : ℕ) (hq : q.natDegree ≤ n')
    (i j : Fin (m + n')) (hj : ¬ (j : ℕ) < n') :
    syl p q m n' i j = (X ^ (m - 1 - (j - n')) * q).coeff (m + n' - 1 - i) := by
  have hi := i.isLt
  have hj' := j.isLt
  simp only [syl, Matrix.of_apply, if_neg hj]
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · congr 1; omega
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt]; omega
  · rfl

lemma syl_det_eq_zero {K : Type*} [Field K] (p q : K[X]) (m n' : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n') (hmn : 1 ≤ m + n') (β : K) (hpβ : p.eval β = 0)
    (hqβ : q.eval β = 0) : (syl p q m n').det = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i => β ^ (m + n' - 1 - (i : ℕ)), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨m + n' - 1, by omega⟩
    simp at this
  · funext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hj : (j : ℕ) < n'
    · have e : ∀ i, syl p q m n' i j = (X ^ (n' - 1 - j) * p).coeff (m + n' - 1 - i) :=
        fun i => syl_col_left p q m n' hp i j hj
      simp_rw [e]
      rw [sum_rev_eval (m + n') _ ?_ β, eval_mul, hpβ, mul_zero]
      calc (X ^ (n' - 1 - (j : ℕ)) * p).natDegree ≤ (n' - 1 - j) + p.natDegree := by
            refine (natDegree_mul_le).trans ?_
            rw [natDegree_X_pow]
        _ < m + n' := by omega
    · have e : ∀ i, syl p q m n' i j = (X ^ (m - 1 - (j - n')) * q).coeff (m + n' - 1 - i) :=
        fun i => syl_col_right p q m n' hq i j hj
      simp_rw [e]
      have hj' := j.isLt
      rw [sum_rev_eval (m + n') _ ?_ β, eval_mul, hqβ, mul_zero]
      calc (X ^ (m - 1 - ((j : ℕ) - n')) * q).natDegree ≤ (m - 1 - (j - n')) + q.natDegree := by
            refine (natDegree_mul_le).trans ?_
            rw [natDegree_X_pow]
        _ < m + n' := by omega

lemma syl_map {R S : Type*} [Semiring R] [Semiring S] (ψ : R →+* S) (p q : R[X]) (m n' : ℕ) :
    (syl p q m n').map ψ = syl (p.map ψ) (q.map ψ) m n' := by
  ext i j
  simp only [syl, Matrix.map_apply, Matrix.of_apply, coeff_map]
  split_ifs <;> simp



lemma cc_toPS {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (r : MvPolynomial (Fin n) F) :
    MvPowerSeries.constantCoeff (toPS (L := L) r) =
      algebraMap F L (MvPolynomial.constantCoeff r) := by
  simp only [toPS, RingHom.coe_comp, Function.comp_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map]

lemma map_toPS_map_cc {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (p : Polynomial (MvPolynomial (Fin n) F)) :
    (p.map (toPS (L := L))).map MvPowerSeries.constantCoeff = (atZero p).map (algebraMap F L) := by
  have e : (MvPowerSeries.constantCoeff).comp (toPS (σ := Fin n) (F := F) (L := L)) =
      (algebraMap F L).comp MvPolynomial.constantCoeff := RingHom.ext fun r => cc_toPS r
  rw [atZero, Polynomial.map_map, Polynomial.map_map, e]

lemma cc_eval {σ L : Type*} [Field L] (P : Polynomial (MvPowerSeries σ L)) (x : MvPowerSeries σ L) :
    MvPowerSeries.constantCoeff (P.eval x) =
      (P.map MvPowerSeries.constantCoeff).eval (MvPowerSeries.constantCoeff x) := by
  rw [eval_map, eval₂_at_apply]

lemma isDomain_mvPS {σ L : Type*} [Field L] : IsDomain (MvPowerSeries σ L) := NoZeroDivisors.to_isDomain _




lemma natDegree_pos_of_monic_irreducible {R : Type*} [CommRing R] [IsDomain R] {h : R[X]}
    (hm : h.Monic) (hi : Irreducible h) : 0 < h.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [hm.natDegree_eq_zero] at h0
  exact hi.not_isUnit (h0 ▸ isUnit_one)

lemma monic_factor {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R[X]] (g : R[X])
    (hg : g.Monic) (hd : g.natDegree ≠ 0) :
    ∃ h g' : R[X], h.Monic ∧ Irreducible h ∧ g'.Monic ∧ g = h * g' ∧
      g'.natDegree < g.natDegree := by
  have hnu : ¬ IsUnit g := fun hu => hd (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨i, hi, q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg.ne_zero
  have hlc : i.leadingCoeff * q.leadingCoeff = 1 := by rw [← leadingCoeff_mul]; exact hg
  obtain ⟨c, hc⟩ : IsUnit i.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
  have hmon : (i * C (↑c⁻¹ : R)).Monic := by
    unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, ← hc, Units.mul_inv]
  have hmon' : (C (↑c : R) * q).Monic := by
    unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hc, hlc]
  have heq : i * q = (i * C (↑c⁻¹ : R)) * (C (↑c : R) * q) := by
    rw [mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  have hirr : Irreducible (i * C (↑c⁻¹ : R)) :=
    (irreducible_mul_isUnit (isUnit_C.mpr c⁻¹.isUnit)).mpr hi
  refine ⟨i * C (↑c⁻¹ : R), C (↑c : R) * q, hmon, hirr, hmon', heq, ?_⟩
  have h1 := natDegree_pos_of_monic_irreducible hmon hirr
  rw [heq, hmon.natDegree_mul hmon']
  omega

lemma card_roots_of_dvd {K : Type*} [Field K] {p Q : K[X]} (hQ0 : Q ≠ 0) (hdvd : p ∣ Q)
    (hQ : Q.roots.card = Q.natDegree) : p.roots.card = p.natDegree := by
  obtain ⟨r, rfl⟩ := hdvd
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hQ0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hQ0
  rw [roots_mul hQ0, Multiset.card_add, natDegree_mul hp0 hr0] at hQ
  have h1 := card_roots' p
  have h2 := card_roots' r
  omega

lemma roots_nodup_of {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (h : ∀ β, p.eval β = 0 → p.derivative.eval β ≠ 0) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp hc
  exact h a h1 h2



section Main

variable {F : Type} [Field F] {n : ℕ}

/-- `f(0, Y)` with coefficients pushed to `L`. -/
noncomputable def qq (L : Type) [Field L] [Algebra F L] (p : Polynomial (MvPolynomial (Fin n) F)) :
    Polynomial L :=
  (atZero p).map (algebraMap F L)

variable {L : Type} [Field L] [Algebra F L]

lemma qq_mul (p r : Polynomial (MvPolynomial (Fin n) F)) : qq L (p * r) = qq L p * qq L r := by
  simp [qq, atZero, Polynomial.map_mul]

lemma qq_one : qq L (1 : Polynomial (MvPolynomial (Fin n) F)) = 1 := by
  simp [qq, atZero]

lemma qq_monic {p : Polynomial (MvPolynomial (Fin n) F)} (hp : p.Monic) : (qq L p).Monic :=
  (hp.map _).map _

lemma qq_natDegree {p : Polynomial (MvPolynomial (Fin n) F)} (hp : p.Monic) :
    (qq L p).natDegree = p.natDegree := by
  have hm0 : (atZero p).Monic := hp.map _
  rw [qq, hm0.natDegree_map, atZero, hp.natDegree_map]

lemma qq_ne_zero {p : Polynomial (MvPolynomial (Fin n) F)} (hp : p.Monic) : qq L p ≠ 0 :=
  (qq_monic hp).ne_zero

lemma qq_dvd {p r : Polynomial (MvPolynomial (Fin n) F)} (h : p ∣ r) : qq L p ∣ qq L r :=
  Polynomial.map_dvd _ (Polynomial.map_dvd _ h)

lemma qq_derivative (p : Polynomial (MvPolynomial (Fin n) F)) :
    qq L (derivative p) = derivative (qq L p) := by
  rw [qq, qq, atZero, atZero, derivative_map, derivative_map]

lemma cc_eval_C (p : Polynomial (MvPolynomial (Fin n) F)) (β : L) :
    MvPowerSeries.constantCoeff ((p.map (toPS (L := L))).eval (MvPowerSeries.C β)) =
      (qq L p).eval β := by
  rw [cc_eval, map_toPS_map_cc, MvPowerSeries.constantCoeff_C]
  rfl

lemma map_comp_eval_zero (p : Polynomial (MvPolynomial (Fin n) F)) :
    p.map ((algebraMap F L).comp (MvPolynomial.eval 0)) = qq L p := by
  rw [qq, atZero, Polynomial.map_map, MvPolynomial.eval_zero]

lemma ringHom_res {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (p q : R[X]) :
    ψ (res p q) = (syl (p.map ψ) (q.map ψ) p.natDegree q.natDegree).det := by
  rw [res, sylv, RingHom.map_det, RingHom.mapMatrix_apply, syl_map]

lemma ringHom_disc {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (p : R[X]) :
    ψ (disc p) = (syl (p.map ψ) (derivative (p.map ψ)) p.natDegree (p.natDegree - 1)).det := by
  rw [disc, sylDeriv, RingHom.map_det, RingHom.mapMatrix_apply, syl_map, derivative_map]

variable {f : Polynomial (MvPolynomial (Fin n) F)}

lemma res_no_common_root (hHR : HenselReady f (MvPolynomial.eval 0))
    {h₁ h₂ : Polynomial (MvPolynomial (Fin n) F)} (hm₁ : h₁.Monic) (hi₁ : Irreducible h₁)
    (hd₁ : h₁ ∣ f) (hm₂ : h₂.Monic) (hi₂ : Irreducible h₂) (hd₂ : h₂ ∣ f) (hne : h₁ ≠ h₂)
    (β : L) (hr₁ : (qq L h₁).eval β = 0) (hr₂ : (qq L h₂).eval β = 0) : False := by
  apply hHR.1 h₁ h₂ hm₁ hi₁ hd₁ hm₂ hi₂ hd₂ hne
  apply (algebraMap F L).injective
  rw [map_zero]
  have e := ringHom_res ((algebraMap F L).comp (MvPolynomial.eval 0)) h₁ h₂
  rw [RingHom.comp_apply] at e
  rw [e, map_comp_eval_zero, map_comp_eval_zero]
  apply syl_det_eq_zero _ _ _ _ (natDegree_map_le.trans (natDegree_map_le))
    (natDegree_map_le.trans (natDegree_map_le)) _ β hr₁ hr₂
  have := natDegree_pos_of_monic_irreducible hm₁ hi₁
  omega

lemma disc_no_double_root (hHR : HenselReady f (MvPolynomial.eval 0))
    {h : Polynomial (MvPolynomial (Fin n) F)} (hm : h.Monic) (hi : Irreducible h) (hd : h ∣ f)
    (β : L) (hr : (qq L h).eval β = 0) : (derivative (qq L h)).eval β ≠ 0 := by
  intro hr'
  apply hHR.2 h hm hi hd
  apply (algebraMap F L).injective
  rw [map_zero]
  have e := ringHom_disc ((algebraMap F L).comp (MvPolynomial.eval 0)) h
  rw [RingHom.comp_apply] at e
  rw [e, map_comp_eval_zero]
  have hpos := natDegree_pos_of_monic_irreducible hm hi
  apply syl_det_eq_zero _ _ _ _ (natDegree_map_le.trans (natDegree_map_le)) _ (by omega) β hr hr'
  refine (natDegree_derivative_le _).trans ?_
  have := (natDegree_map_le (f := algebraMap F L) (p := atZero h)).trans
    (natDegree_map_le (f := MvPolynomial.constantCoeff) (p := h))
  unfold qq
  omega

lemma split_of_dvd (hmon : f.Monic) {d : ℕ} (hd : f.natDegree = d)
    (hsplit : (qq L f).roots.card = d) {p : Polynomial (MvPolynomial (Fin n) F)} (hp : p.Monic)
    (hdvd : p ∣ f) : (qq L p).roots.card = (qq L p).natDegree :=
  card_roots_of_dvd (qq_ne_zero hmon) (qq_dvd hdvd) (by rw [hsplit, qq_natDegree hmon, hd])

/-- A chosen power-series root of `h` with constant term `β`. -/
noncomputable def Ψ (L : Type) [Field L] [Algebra F L] (h : Polynomial (MvPolynomial (Fin n) F))
    (β : L) : MvPowerSeries (Fin n) L :=
  open Classical in
  if H : ∃ Φ : MvPowerSeries (Fin n) L, (h.map (toPS (L := L))).eval Φ = 0 ∧
      MvPowerSeries.constantCoeff Φ = β then H.choose else 0

lemma Ψ_spec (hHR : HenselReady f (MvPolynomial.eval 0)) {h : Polynomial (MvPolynomial (Fin n) F)}
    (hm : h.Monic) (hi : Irreducible h) (hdf : h ∣ f) {β : L} (hβ : β ∈ (qq L h).roots) :
    (h.map (toPS (L := L))).eval (Ψ L h β) = 0 ∧ MvPowerSeries.constantCoeff (Ψ L h β) = β := by
  have hroot : (qq L h).eval β = 0 := (mem_roots (qq_ne_zero hm)).mp hβ
  have hex : ∃ Φ : MvPowerSeries (Fin n) L, (h.map (toPS (L := L))).eval Φ = 0 ∧
      MvPowerSeries.constantCoeff Φ = β := by
    obtain ⟨Φ, h1, h2⟩ := hensel (h.map (toPS (L := L))) (MvPowerSeries.C β)
      (by rw [cc_eval_C]; exact hroot)
      (by rw [derivative_map, cc_eval_C, qq_derivative]
          exact disc_no_double_root hHR hm hi hdf β hroot)
    exact ⟨Φ, h1, by rw [h2, MvPowerSeries.constantCoeff_C]⟩
  unfold Ψ
  rw [dif_pos hex]
  exact hex.choose_spec

lemma layer1 (hHR : HenselReady f (MvPolynomial.eval 0)) (hmon : f.Monic) {d : ℕ}
    (hd : f.natDegree = d) (hsplit : (qq L f).roots.card = d)
    {h : Polynomial (MvPolynomial (Fin n) F)} (hm : h.Monic) (hi : Irreducible h) (hdf : h ∣ f) :
    h.map (toPS (L := L)) = ((qq L h).roots.map fun β => X - C (Ψ L h β)).prod := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n) L) := isDomain_mvPS
  set P := h.map (toPS (L := L)) with hPdef
  have hPm : P.Monic := hm.map _
  have hPd : P.natDegree = h.natDegree := hm.natDegree_map _
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hnd : (qq L h).roots.Nodup :=
    roots_nodup_of (qq_ne_zero hm) (fun β hβ => disc_no_double_root hHR hm hi hdf β hβ)
  set M := (qq L h).roots.map (Ψ L h) with hMdef
  have hMnd : M.Nodup := by
    refine hnd.map_on (fun x hx y hy hxy => ?_)
    have h1 := (Ψ_spec hHR hm hi hdf hx).2
    have h2 := (Ψ_spec hHR hm hi hdf hy).2
    rw [← h1, ← h2, hxy]
  have hMle : M ≤ P.roots := by
    rw [Multiset.le_iff_subset hMnd]
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hP0).mpr (Ψ_spec hHR hm hi hdf hβ).1
  have hsp := split_of_dvd hmon hd hsplit hm hdf
  have hcard : P.roots.card ≤ M.card := by
    rw [Multiset.card_map, hsp, qq_natDegree hm, ← hPd]
    exact card_roots' P
  have hMeq : M = P.roots := Multiset.eq_of_le_of_card_le hMle hcard
  have hProots : P.roots.card = P.natDegree := by
    rw [← hMeq, Multiset.card_map, hsp, qq_natDegree hm, hPd]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hProots]
  rw [← hMeq, hMdef, Multiset.map_map]
  rfl

lemma layer2 (hHR : HenselReady f (MvPolynomial.eval 0)) (hmon : f.Monic) {d : ℕ}
    (hd : f.natDegree = d) (hsplit : (qq L f).roots.card = d) :
    ∀ N : ℕ, ∀ g' : Polynomial (MvPolynomial (Fin n) F), g'.Monic → g' ∣ f → g'.natDegree ≤ N →
      ∀ Θ : MvPowerSeries (Fin n) L, (g'.map (toPS (L := L))).eval Θ = 0 →
        ∃ (h : Polynomial (MvPolynomial (Fin n) F)) (β : L), h.Monic ∧ Irreducible h ∧ h ∣ f ∧
          β ∈ (qq L h).roots ∧ Θ = Ψ L h β := by
  classical
  intro N
  induction N with
  | zero =>
    intro g' hg' hdvd hN Θ hΘ
    have : g' = 1 := hg'.natDegree_eq_zero.mp (by omega)
    subst this
    simp at hΘ
  | succ N ih =>
    intro g' hg' hdvd hN Θ hΘ
    by_cases h0 : g'.natDegree = 0
    · have : g' = 1 := hg'.natDegree_eq_zero.mp h0
      subst this
      simp at hΘ
    obtain ⟨h, g'', hm, hi, hg'', rfl, hlt⟩ := monic_factor g' hg' h0
    rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hΘ
    rcases hΘ with hΘ | hΘ
    · have hdf : h ∣ f := dvd_trans (dvd_mul_right h g'') hdvd
      rw [layer1 hHR hmon hd hsplit hm hi hdf, eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hΘ
      obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp hΘ
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hy
      refine ⟨h, β, hm, hi, hdf, hβ, ?_⟩
      simp only [eval_sub, eval_X, eval_C] at hy0
      exact sub_eq_zero.mp hy0
    · exact ih g'' hg'' (dvd_trans (dvd_mul_left g'' h) hdvd) (by omega) Θ hΘ

lemma psRoot_eq (hHR : HenselReady f (MvPolynomial.eval 0)) (hmon : f.Monic) {d : ℕ}
    (hd : f.natDegree = d) (hsplit : (qq L f).roots.card = d)
    {h : Polynomial (MvPolynomial (Fin n) F)} (hm : h.Monic) (hi : Irreducible h) (hdf : h ∣ f)
    {β : L} (hβ : β ∈ (qq L h).roots) : psRoot f L β = Ψ L h β := by
  classical
  have hex : ∃ Φ : MvPowerSeries (Fin n) L, MvPowerSeries.constantCoeff Φ = β ∧
      (f.map (toPS (L := L))).eval Φ = 0 :=
    ⟨Ψ L h β, (Ψ_spec hHR hm hi hdf hβ).2,
      eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdf) (Ψ_spec hHR hm hi hdf hβ).1⟩
  unfold psRoot
  rw [dif_pos hex]
  obtain ⟨hc, hz⟩ := hex.choose_spec
  obtain ⟨h', β', hm', hi', hdf', hβ', heq⟩ :=
    layer2 hHR hmon hd hsplit f.natDegree f hmon dvd_rfl le_rfl _ hz
  have hββ' : β' = β := by rw [← hc, heq, (Ψ_spec hHR hm' hi' hdf' hβ').2]
  subst hββ'
  by_cases hhh : h = h'
  · subst hhh
    exact heq
  · exfalso
    exact res_no_common_root hHR hm hi hdf hm' hi' hdf' hhh β'
      ((mem_roots (qq_ne_zero hm)).mp hβ) ((mem_roots (qq_ne_zero hm')).mp hβ')

lemma layer3 (hHR : HenselReady f (MvPolynomial.eval 0)) (hmon : f.Monic) {d : ℕ}
    (hd : f.natDegree = d) (hsplit : (qq L f).roots.card = d) :
    ∀ N : ℕ, ∀ g' : Polynomial (MvPolynomial (Fin n) F), g'.Monic → g' ∣ f → g'.natDegree ≤ N →
      g'.map (toPS (L := L)) = ((qq L g').roots.map fun β => X - C (psRoot f L β)).prod := by
  classical
  intro N
  induction N with
  | zero =>
    intro g' hg' hdvd hN
    have : g' = 1 := hg'.natDegree_eq_zero.mp (by omega)
    subst this
    rw [qq_one]
    simp
  | succ N ih =>
    intro g' hg' hdvd hN
    by_cases h0 : g'.natDegree = 0
    · have : g' = 1 := hg'.natDegree_eq_zero.mp h0
      subst this
      rw [qq_one]
      simp
    obtain ⟨h, g'', hm, hi, hg'', rfl, hlt⟩ := monic_factor g' hg' h0
    have hdf : h ∣ f := dvd_trans (dvd_mul_right h g'') hdvd
    have hdf'' : g'' ∣ f := dvd_trans (dvd_mul_left g'' h) hdvd
    have hne : qq L h * qq L g'' ≠ 0 := by rw [← qq_mul]; exact qq_ne_zero hg'
    rw [Polynomial.map_mul, qq_mul, roots_mul hne, Multiset.map_add, Multiset.prod_add,
      ih g'' hg'' hdf'' (by omega), layer1 hHR hmon hd hsplit hm hi hdf]
    congr 1
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro β hβ
    rw [psRoot_eq hHR hmon hd hsplit hm hi hdf hβ]

end Main

end P2M_f7f05836

open P2M_f7f05836

theorem solution (F : Type) [Field F] (n d k : ℕ) (f g : Polynomial (MvPolynomial (Fin n) F))
    (hmon : f.Monic) (hd : f.natDegree = d) (hHR : HenselReady f (MvPolynomial.eval 0))
    (L : Type) [Field L] [Algebra F L]
    (hsplit : ((atZero f).map (algebraMap F L)).roots.card = d)
    (hg : g.Monic) (hk : g.natDegree = k) (hdiv : g ∣ f) :
    ∃ S : Multiset L, S ≤ ((atZero f).map (algebraMap F L)).roots ∧ S.card = k ∧
      g.map (toPS (L := L)) = (S.map fun β => X - C (psRoot f L β)).prod ∧
      ∀ j ∈ Finset.Icc 1 k, esym j S ∈ Set.range (algebraMap F L) := by
  classical
  have hsplit' : (qq L f).roots.card = d := hsplit
  have hroots := split_of_dvd hmon hd hsplit' hg hdiv
  have hdeg : (qq L g).natDegree = k := by rw [qq_natDegree hg, hk]
  refine ⟨(qq L g).roots, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.roots.le_of_dvd (qq_ne_zero hmon) (qq_dvd hdiv)
  · rw [hroots, hdeg]
  · exact layer3 hHR hmon hd hsplit' g.natDegree g hg hdiv le_rfl
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hcoeff := coeff_eq_esymm_roots_of_card hroots (k := k - j) (by omega)
    rw [hdeg, (qq_monic hg).leadingCoeff, one_mul, show k - (k - j) = j by omega] at hcoeff
    refine ⟨(-1) ^ j * (atZero g).coeff (k - j), ?_⟩
    have hc : (qq L g).coeff (k - j) = algebraMap F L ((atZero g).coeff (k - j)) := by
      simp [qq, coeff_map]
    rw [map_mul, map_pow, map_neg, map_one, ← hc, hcoeff, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul]
    rfl
