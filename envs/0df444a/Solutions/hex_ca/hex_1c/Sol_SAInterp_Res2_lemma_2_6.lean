-- Prove2me | solution 1 for SAInterp.Res2.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:52:27.458862+00:00
-- url     : https://prove2.me/submissions/7a73a3f9-2713-47a1-95e9-66e3e8bf5c5e

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_a9.hex_3c.Def_SAInterp_Res2_SherAdams

namespace SA26
open MultiplierAssoc206.Resolution SAInterp.Res2 MvPolynomial
open Classical

variable {α : Type}

/-- the variable of a literal -/
def var (l : Literal α) : α ⊕ α := if l.2 then Sum.inl l.1 else Sum.inr l.1

/-- the literal of a variable -/
def lit (v : α ⊕ α) : Literal α := Sum.elim (fun i => (i, true)) (fun i => (i, false)) v

theorem var_lit (v : α ⊕ α) : var (lit v) = v := by
  cases v <;> simp [var, lit]

theorem lit_var (l : Literal α) : lit (var l) = l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [var, lit]

theorem var_inj : Function.Injective (var : Literal α → α ⊕ α) :=
  Function.LeftInverse.injective lit_var

theorem lit_inj : Function.Injective (lit : α ⊕ α → Literal α) :=
  Function.LeftInverse.injective var_lit

theorem litPoly_eq (l : Literal α) : litPoly l = X (var l) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [litPoly, var, xv, xbar]

/-- exponent vector of a conjunction -/
noncomputable def ex (C : Conjunction α) : α ⊕ α →₀ ℕ := ∑ l ∈ C, Finsupp.single (var l) 1

theorem conjPoly_eq (C : Conjunction α) : conjPoly C = monomial (ex C) 1 := by
  unfold conjPoly ex
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, litPoly_eq, X, monomial_mul, one_mul]

/-- degree of an exponent vector -/
def dg (m : α ⊕ α →₀ ℕ) : ℕ := m.sum fun _ e => e

theorem dg_add (a b : α ⊕ α →₀ ℕ) : dg (a + b) = dg a + dg b := by
  unfold dg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem dg_single (v : α ⊕ α) (k : ℕ) : dg (Finsupp.single v k) = k := by
  unfold dg
  exact Finsupp.sum_single_index rfl

theorem deg_mono (m : α ⊕ α →₀ ℕ) : (monomial m (1 : ℝ)).totalDegree = dg m :=
  totalDegree_monomial m one_ne_zero

/-- literals of the variables occurring in `m` -/
noncomputable def litset (m : α ⊕ α →₀ ℕ) : Conjunction α := m.support.image lit

theorem card_litset (m : α ⊕ α →₀ ℕ) : (litset m).card ≤ dg m := by
  unfold litset dg
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  refine Finset.sum_le_sum fun v hv => ?_
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

theorem ex_litset (m : α ⊕ α →₀ ℕ) (h : ∀ v, m v ≤ 1) : ex (litset m) = m := by
  unfold ex litset
  rw [Finset.sum_image (fun a _ b _ hab => lit_inj hab)]
  ext w
  rw [Finsupp.finset_sum_apply]
  simp only [var_lit, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' m.support w (fun _ => 1)]
  by_cases hw : w ∈ m.support
  · rw [if_pos hw]
    have := h w
    have h2 := Finsupp.mem_support_iff.1 hw
    omega
  · rw [if_neg hw]
    exact (Finsupp.notMem_support_iff.1 hw).symm

section design
variable {d : ℕ} {D : DualPoly α → ℝ}

theorem D_zero (hD : IsDesign d D) : D 0 = 0 := by
  have := hD.linearity 0 0 0 0 (by simp) (by simp)
  simpa using this

theorem D_add (hD : IsDesign d D) (p q : DualPoly α) (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : D (p + q) = D p + D q := by
  have := hD.linearity 1 1 p q hp hq
  simpa using this

theorem D_sub (hD : IsDesign d D) (p q : DualPoly α) (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : D (p - q) = D p - D q := by
  have := hD.linearity 1 (-1) p q hp hq
  simp only [one_smul, neg_smul, one_mul, neg_mul] at this
  rw [sub_eq_add_neg, this]; ring

theorem D_smul (hD : IsDesign d D) (c : ℝ) (p : DualPoly α) (hp : p.totalDegree ≤ d) :
    D (c • p) = c * D p := by
  have := hD.linearity c 0 p 0 hp (by simp)
  simpa using this

theorem deg_sum_le {ι : Type} (s : Finset ι) (f : ι → DualPoly α)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d :=
  (totalDegree_finset_sum s f).trans (Finset.sup_le h)

theorem D_sum (hD : IsDesign d D) {ι : Type} (s : Finset ι) (f : ι → DualPoly α)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using D_zero hD
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      D_add hD _ _ (h a (Finset.mem_insert_self a s))
        (deg_sum_le s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem deg_bool (j : α) : ((xv j ^ 2 - xv j : DualPoly α)).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · unfold xv; rw [totalDegree_X_pow]
  · unfold xv; rw [totalDegree_X]; norm_num

theorem deg_comp (j : α) : ((1 - xv j - xbar j : DualPoly α)).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · unfold xv; rw [totalDegree_X]
  · unfold xbar; rw [totalDegree_X]

/-- multilinearisation: `D` of a monomial is `D` of the conjunction of its variables -/
theorem D_mono (hD : IsDesign d D) : ∀ (k : ℕ) (m : α ⊕ α →₀ ℕ), dg m = k → dg m ≤ d →
    D (monomial m 1) = D (conjPoly (litset m)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hk hmd
    by_cases hml : ∀ v, m v ≤ 1
    · rw [conjPoly_eq, ex_litset m hml]
    · push_neg at hml
      obtain ⟨v, hv⟩ := hml
      set m2 : α ⊕ α →₀ ℕ := m - Finsupp.single v 2 with hm2
      set m1 : α ⊕ α →₀ ℕ := m2 + Finsupp.single v 1 with hm1
      have em : m = m2 + Finsupp.single v 2 := by
        ext w
        simp only [hm2, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp only [if_true]; omega
        · simp [hw]
      have hdm : dg m = dg m2 + 2 := by rw [em, dg_add, dg_single]
      have hdm1 : dg m1 = dg m2 + 1 := by rw [hm1, dg_add, dg_single]
      have hls : litset m1 = litset m := by
        unfold litset
        congr 1
        ext w
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, em, hm1]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        by_cases hw : v = w <;> simp [hw]
      have hrec : D (monomial m1 1) = D (conjPoly (litset m)) := by
        rw [← hls]
        exact ih (dg m1) (by omega) m1 rfl (by omega)
      have e2 : (monomial m (1 : ℝ)) = monomial m2 1 * X v ^ 2 := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul, ← em]
      have e1 : (monomial m1 (1 : ℝ)) = monomial m2 1 * X v := by
        rw [X, monomial_mul, one_mul]
      have hd2 : (monomial m2 (1 : ℝ)).totalDegree + 2 ≤ d := by rw [deg_mono]; omega
      have hd1 : (monomial m1 (1 : ℝ)).totalDegree ≤ d := by rw [deg_mono]; omega
      rw [← hrec]
      rcases v with j | j
      · have e : (monomial m (1 : ℝ)) =
            monomial m2 1 * (xv j ^ 2 - xv j) + monomial m1 1 := by
          rw [e2, e1]; unfold xv; ring
        have hdB : (monomial m2 (1 : ℝ) * (xv j ^ 2 - xv j)).totalDegree ≤ d :=
          (totalDegree_mul _ _).trans (by have := deg_bool j; omega)
        rw [e, D_add hD _ _ hdB hd1, hD.booleanity _ j hd2, zero_add]
      · have hdx : (monomial m2 (1 : ℝ) * xv j).totalDegree + 1 ≤ d := by
          have h1 := totalDegree_mul (monomial m2 (1 : ℝ)) (xv j)
          have h2 : (xv j : DualPoly α).totalDegree = 1 := by unfold xv; rw [totalDegree_X]
          omega
        have hdy : (monomial m2 (1 : ℝ) * xbar j).totalDegree + 1 ≤ d := by
          have h1 := totalDegree_mul (monomial m2 (1 : ℝ)) (xbar j)
          have h2 : (xbar j : DualPoly α).totalDegree = 1 := by unfold xbar; rw [totalDegree_X]
          omega
        have e : (monomial m (1 : ℝ)) =
            ((monomial m1 1 + monomial m2 1 * (xv j ^ 2 - xv j)) +
              (monomial m2 1 * xv j) * (1 - xv j - xbar j)) -
              (monomial m2 1 * xbar j) * (1 - xv j - xbar j) := by
          rw [e2, e1]; unfold xv xbar; ring
        have hdB : (monomial m2 (1 : ℝ) * (xv j ^ 2 - xv j)).totalDegree ≤ d :=
          (totalDegree_mul _ _).trans (by have := deg_bool j; omega)
        have hdC : ((monomial m2 (1 : ℝ) * xv j) * (1 - xv j - xbar j)).totalDegree ≤ d :=
          (totalDegree_mul _ _).trans (by have := deg_comp j; omega)
        have hdE : ((monomial m2 (1 : ℝ) * xbar j) * (1 - xv j - xbar j)).totalDegree ≤ d :=
          (totalDegree_mul _ _).trans (by have := deg_comp j; omega)
        have hs1 : (monomial m1 (1 : ℝ) + monomial m2 1 * (xv j ^ 2 - xv j)).totalDegree ≤ d :=
          (totalDegree_add _ _).trans (max_le hd1 hdB)
        have hs2 : ((monomial m1 (1 : ℝ) + monomial m2 1 * (xv j ^ 2 - xv j)) +
            (monomial m2 1 * xv j) * (1 - xv j - xbar j)).totalDegree ≤ d :=
          (totalDegree_add _ _).trans (max_le hs1 hdC)
        rw [e, D_sub hD _ _ hs2 hdE, D_add hD _ _ hs1 hdC, D_add hD _ _ hd1 hdB,
          hD.booleanity _ j hd2, hD.complementarity _ j hdx, hD.complementarity _ j hdy]
        ring

theorem dg_ex (K : Conjunction α) : dg (ex K) = K.card := by
  unfold ex
  induction K using Finset.induction_on with
  | empty => simp [dg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dg_add, dg_single, Finset.card_insert_of_notMem ha, ih]
    omega

theorem ex_ge (C : Conjunction α) (l : Literal α) (hl : l ∈ C) : 1 ≤ ex C (var l) := by
  unfold ex
  rw [Finsupp.finset_sum_apply]
  have : (Finsupp.single (var l) 1 : α ⊕ α →₀ ℕ) (var l) ≤
      ∑ i ∈ C, (Finsupp.single (var i) 1 : α ⊕ α →₀ ℕ) (var l) :=
    Finset.single_le_sum (f := fun i => (Finsupp.single (var i) 1 : α ⊕ α →₀ ℕ) (var l))
      (fun _ _ => Nat.zero_le _) hl
  simpa using this

theorem wit_neg (Ci : Clause α) (K : Conjunction α) (h : clauseNeg Ci ⊆ K) : Witnesses K Ci := by
  intro a ha ⟨l, hl, hsat⟩
  have h1 : negLit l ∈ K := h (Finset.mem_image_of_mem _ hl)
  have h2 := ha _ h1
  unfold LitSat negLit at *
  simp only at h2
  rw [hsat] at h2
  cases hb : l.2 <;> simp [hb] at h2

/-- every multiple of a clause axiom of degree `≤ d` is killed -/
theorem kill (hD : IsDesign d D) (F : CNF α) (hN : IsNonwitnessing F d D) (Ci : Clause α)
    (hCi : Ci ∈ F) (p : DualPoly α)
    (hdeg : (p * conjPoly (clauseNeg Ci)).totalDegree ≤ d) :
    D (p * conjPoly (clauseNeg Ci)) = 0 := by
  set e := ex (clauseNeg Ci) with he
  have hterm : ∀ m ∈ p.support, dg (m + e) ≤ d := by
    intro m hm
    have hmem : m + e ∈ (p * monomial e (1 : ℝ)).support := by
      rw [mem_support_iff, coeff_mul_monomial, mul_one]
      exact mem_support_iff.1 hm
    have := le_totalDegree hmem
    rw [conjPoly_eq] at hdeg
    exact this.trans hdeg
  have hexp : p * conjPoly (clauseNeg Ci) =
      ∑ m ∈ p.support, (coeff m p) • monomial (m + e) (1 : ℝ) := by
    conv_lhs => rw [← support_sum_monomial_coeff p]
    rw [Finset.sum_mul, conjPoly_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_mul, smul_monomial, smul_eq_mul]
  have hz : ∀ m ∈ p.support, D (monomial (m + e) (1 : ℝ)) = 0 := by
    intro m hm
    rw [D_mono hD _ _ rfl (hterm m hm)]
    refine hN Ci hCi _ (wit_neg Ci _ ?_) ((card_litset _).trans (hterm m hm))
    intro l hl
    unfold litset
    rw [Finset.mem_image]
    refine ⟨var l, ?_, lit_var l⟩
    rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
    have : 1 ≤ e (var l) := ex_ge (clauseNeg Ci) l hl
    omega
  have hdm : ∀ m ∈ p.support, (monomial (m + e) (1 : ℝ)).totalDegree ≤ d := by
    intro m hm; rw [deg_mono]; exact hterm m hm
  rw [hexp, D_sum hD _ _ (fun m hm => (totalDegree_smul_le _ _).trans (hdm m hm))]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [D_smul hD _ _ (hdm m hm), hz m hm, mul_zero]

theorem kill_bool (hD : IsDesign d D) (q : DualPoly α) (j : α)
    (hdeg : (q * (xv j ^ 2 - xv j)).totalDegree ≤ d) : D (q * (xv j ^ 2 - xv j)) = 0 := by
  by_cases hq : q = 0
  · rw [hq, zero_mul]; exact D_zero hD
  · have hne : (xv j ^ 2 - xv j : DualPoly α) ≠ 0 := by
      intro h
      have := congrArg (coeff (Finsupp.single (Sum.inl j) 2)) h
      unfold xv at this
      rw [X_pow_eq_monomial, X, coeff_sub, coeff_monomial, coeff_monomial] at this
      simp [Finsupp.single_eq_single_iff] at this
    have h2 : 2 ≤ (xv j ^ 2 - xv j : DualPoly α).totalDegree := by
      have hmem : Finsupp.single (Sum.inl j) 2 ∈ (xv j ^ 2 - xv j : DualPoly α).support := by
        rw [mem_support_iff]
        unfold xv
        rw [X_pow_eq_monomial, X, coeff_sub, coeff_monomial, coeff_monomial]
        simp [Finsupp.single_eq_single_iff]
      have := le_totalDegree hmem
      simpa using this
    have := totalDegree_mul_of_isDomain hq hne
    exact hD.booleanity q j (by omega)

theorem kill_comp (hD : IsDesign d D) (r : DualPoly α) (j : α)
    (hdeg : (r * (1 - xv j - xbar j)).totalDegree ≤ d) : D (r * (1 - xv j - xbar j)) = 0 := by
  by_cases hr : r = 0
  · rw [hr, zero_mul]; exact D_zero hD
  · have h0 : (0 : α ⊕ α →₀ ℕ) ≠ Finsupp.single (Sum.inl j) 1 := fun h => by
      have := congrArg (fun f => f (Sum.inl j)) h
      simp at this
    have hmem : Finsupp.single (Sum.inl j) 1 ∈ (1 - xv j - xbar j : DualPoly α).support := by
      rw [mem_support_iff]
      unfold xv xbar
      rw [X, X, coeff_sub, coeff_sub, coeff_monomial, coeff_monomial, coeff_one]
      simp [Finsupp.single_eq_single_iff, h0]
    have hne : (1 - xv j - xbar j : DualPoly α) ≠ 0 := by
      intro h; rw [h] at hmem; simp at hmem
    have h1 : 1 ≤ (1 - xv j - xbar j : DualPoly α).totalDegree := by
      have := le_totalDegree hmem
      simpa using this
    have := totalDegree_mul_of_isDomain hr hne
    exact hD.complementarity r j (by omega)

end design
end SA26

open MultiplierAssoc206.Resolution SAInterp.Res2 SA26 MvPolynomial in
theorem solution {α : Type} [Fintype α] (F : CNF α) (d : ℕ) :
    ((∃ D : DualPoly α → ℝ, IsDesign d D ∧ IsNonwitnessing F d D) →
      ∀ π : NSRefutation F, d < π.degree) ∧
    ((∃ D : DualPoly α → ℝ, IsPseudoexpectation d D ∧ IsNonwitnessing F d D) →
      ∀ π : SARefutation F, d < π.degree) := by
  classical
  constructor
  · rintro ⟨D, hD, hN⟩ π
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ C ∈ F, (π.p C * conjPoly (clauseNeg C)).totalDegree ≤ d := fun C hC =>
      (Finset.le_sup (f := fun C => (π.p C * conjPoly (clauseNeg C)).totalDegree) hC).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hcon))
    have h2 : ∀ j, (π.q j * (xv j ^ 2 - xv j)).totalDegree ≤ d := fun j =>
      (Finset.le_sup (f := fun j => (π.q j * (xv j ^ 2 - xv j)).totalDegree)
        (Finset.mem_univ j)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hcon))
    have h3 : ∀ j, (π.r j * (1 - xv j - xbar j)).totalDegree ≤ d := fun j =>
      (Finset.le_sup (f := fun j => (π.r j * (1 - xv j - xbar j)).totalDegree)
        (Finset.mem_univ j)).trans ((le_max_right _ _).trans hcon)
    have hid := congrArg D π.identity
    have h23 : ∀ j ∈ (Finset.univ : Finset α),
        (π.q j * (xv j ^ 2 - xv j) + π.r j * (1 - xv j - xbar j)).totalDegree ≤ d := fun j _ =>
      (totalDegree_add _ _).trans (max_le (h2 j) (h3 j))
    rw [D_add hD _ _ (deg_sum_le _ _ h1) (deg_sum_le _ _ h23), D_sum hD _ _ h1,
      D_sum hD _ _ h23, hD.normalization] at hid
    have z1 : ∑ C ∈ F, D (π.p C * conjPoly (clauseNeg C)) = 0 :=
      Finset.sum_eq_zero fun C hC => kill hD F hN C hC _ (h1 C hC)
    have z2 : ∑ j : α, D (π.q j * (xv j ^ 2 - xv j) + π.r j * (1 - xv j - xbar j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [D_add hD _ _ (h2 j) (h3 j), kill_bool hD _ j (h2 j), kill_comp hD _ j (h3 j), add_zero]
    rw [z1, z2] at hid
    norm_num at hid
  · rintro ⟨D, ⟨hD, hpos⟩, hN⟩ π
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ C ∈ F, (π.p C * conjPoly (clauseNeg C)).totalDegree ≤ d := fun C hC =>
      (Finset.le_sup (f := fun C => (π.p C * conjPoly (clauseNeg C)).totalDegree) hC).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hcon)))
    have h2 : ∀ i ∈ (Finset.univ : Finset α), (π.q i * (xv i ^ 2 - xv i)).totalDegree ≤ d :=
      fun i hi => (Finset.le_sup (f := fun i => (π.q i * (xv i ^ 2 - xv i)).totalDegree) hi).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hcon)))
    have h3 : ∀ i ∈ (Finset.univ : Finset α), (π.r i * (xv i + xbar i - 1)).totalDegree ≤ d :=
      fun i hi => (Finset.le_sup (f := fun i => (π.r i * (xv i + xbar i - 1)).totalDegree) hi).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hcon))
    have h4 : ∀ K ∈ π.J.support, K.card ≤ d := fun K hK =>
      (Finset.le_sup (f := Finset.card) hK).trans ((le_max_right _ _).trans hcon)
    have h4' : ∀ K ∈ π.J.support, (π.J K • conjPoly K).totalDegree ≤ d := by
      intro K hK
      refine (totalDegree_smul_le _ _).trans ?_
      rw [conjPoly_eq, deg_mono, dg_ex]
      exact h4 K hK
    have hJ : π.J.sum (fun D c => c • conjPoly D) = ∑ K ∈ π.J.support, π.J K • conjPoly K := rfl
    have hid := congrArg D π.identity
    rw [hJ] at hid
    have dA := deg_sum_le _ _ h1
    have dB := deg_sum_le _ _ h2
    have dC := deg_sum_le _ _ h3
    have dJ := deg_sum_le _ _ h4'
    have dAB := (totalDegree_add _ _).trans (max_le dA dB)
    have dABC := (totalDegree_add _ _).trans (max_le dAB dC)
    rw [D_add hD _ _ dABC dJ, D_add hD _ _ dAB dC, D_add hD _ _ dA dB, D_sum hD _ _ h1,
      D_sum hD _ _ h2, D_sum hD _ _ h3, D_sum hD _ _ h4'] at hid
    have z1 : ∑ C ∈ F, D (π.p C * conjPoly (clauseNeg C)) = 0 :=
      Finset.sum_eq_zero fun C hC => kill hD F hN C hC _ (h1 C hC)
    have z2 : ∑ i : α, D (π.q i * (xv i ^ 2 - xv i)) = 0 :=
      Finset.sum_eq_zero fun i hi => kill_bool hD _ i (h2 i hi)
    have z3 : ∑ i : α, D (π.r i * (xv i + xbar i - 1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have e : π.r i * (xv i + xbar i - 1) = (-π.r i) * (1 - xv i - xbar i) := by ring
        have := h3 i hi
        rw [e] at this ⊢
        exact kill_comp hD _ i this
    have z4 : 0 ≤ ∑ K ∈ π.J.support, D (π.J K • conjPoly K) :=
      Finset.sum_nonneg fun K hK => by
        have hdK : (conjPoly K).totalDegree ≤ d := by
          rw [conjPoly_eq, deg_mono, dg_ex]; exact h4 K hK
        rw [D_smul hD _ _ hdK]
        exact mul_nonneg (π.J_nonneg K) (hpos K (h4 K hK))
    have hm1 : D (-1) = -1 := by
      have := D_smul hD (-1) (1 : DualPoly α) (by simp)
      rw [hD.normalization] at this
      simpa using this
    rw [z1, z2, z3, hm1] at hid
    linarith
