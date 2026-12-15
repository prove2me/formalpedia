-- Prove2me | solution 1 for PartialHomog.Threshold.corollary_B_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:54.985613+00:00
-- url     : https://prove2.me/submissions/0145d9b1-472f-4dec-9ef3-af574aa93608

import Mathlib
import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
import Definitions.hex_4b.hex_1d.Def_PartialHomog_Threshold_Circuit

open MvPolynomial

namespace PartialHomog.Threshold

lemma hc1_mul {R : Type*} [CommRing R] {N : ℕ} (p q : MvPolynomial (Fin N) R) :
    homogeneousComponent 1 (p * q) =
      C (constantCoeff p) * homogeneousComponent 1 q +
        C (constantCoeff q) * homogeneousComponent 1 p := by
  ext d
  rw [coeff_homogeneousComponent, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_homogeneousComponent, coeff_homogeneousComponent]
  by_cases hd : d.degree = 1
  · simp only [hd, if_true]
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    rw [coeff_mul]
    have : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, coeff x.1 p * coeff x.2 q =
        ∑ x ∈ ({(0, d), (d, 0)} : Finset ((Fin N →₀ ℕ) × (Fin N →₀ ℕ))), coeff x.1 p * coeff x.2 q := by
      symm
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      · intro x hx hx2
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
        exfalso
        have h1 : x.1 ≠ 0 := fun h => hx2.1 (by ext <;> simp [h, ← hx]) 
        have h2 : x.2 ≠ 0 := fun h => hx2.2 (by ext <;> simp [h, ← hx])
        have h3 : x.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).mp h)
        have h4 : x.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).mp h)
        have : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree _ _
        rw [hx] at this
        omega
    rw [this, Finset.sum_pair (by simp [hd0.symm])]
    simp [constantCoeff_eq]
    ring
  · simp [hd]


lemma hc1_finprod {R : Type*} [CommRing R] {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    homogeneousComponent 1 (∏ i ∈ s, f i) =
      ∑ j ∈ s, C (∏ l ∈ s.erase j, constantCoeff (f l)) * homogeneousComponent 1 (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using homogeneousComponent_eq_zero 1 (1 : MvPolynomial (Fin N) R) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hc1_mul, ih, Finset.sum_insert ha, map_prod, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · rw [Finset.sum_congr rfl]
      intro j hj
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hj), Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h)), map_mul]
      ring

lemma hc1_listprod {R : Type*} [CommRing R] {N : ℕ} (L : List (MvPolynomial (Fin N) R)) :
    homogeneousComponent 1 L.prod =
      ∑ j : Fin L.length, C (∏ l ∈ Finset.univ.erase j, constantCoeff L[l]) *
        homogeneousComponent 1 L[j] := by
  conv_lhs => rw [← Fin.prod_univ_getElem L]
  exact hc1_finprod _ _

lemma hc1_listprod' {R : Type*} [CommRing R] {N : ℕ} {α : Type*} (L : List α)
    (f : α → MvPolynomial (Fin N) R) :
    homogeneousComponent 1 (L.map f).prod =
      ∑ j : Fin L.length, C (∏ l ∈ Finset.univ.erase j, constantCoeff (f L[l])) *
        homogeneousComponent 1 (f L[j]) := by
  have h : (L.map f).prod = ∏ i : Fin L.length, f L[i] := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [h]
  exact hc1_finprod _ _

lemma partGe_eq {R : Type*} [CommRing R] {N : ℕ} (d D : ℕ) (P : MvPolynomial (Fin N) R)
    (h : P.totalDegree ≤ D) :
    partGe d P = ∑ i ∈ (Finset.range (D + 1)).filter (fun i => d ≤ i), homogeneousComponent i P := by
  unfold partGe
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i hi hi2
    simp only [Finset.mem_filter, Finset.mem_range] at hi hi2
    apply homogeneousComponent_eq_zero
    by_contra hc
    exact hi2 ⟨by omega, hi.2⟩

namespace Circuit
variable {R : Type*} [CommRing R] {N K : ℕ}

lemma value_sum (Φ : Circuit R N K) (v : Fin Φ.size) (terms : List (R × Fin v.val))
    (h : Φ.gate v = Gate.sum terms) :
    Φ.value v = (terms.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value]
  simp [h]

lemma value_prod (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    Φ.value v = ((Φ.prodInputs v).map Φ.value).prod := by
  obtain ⟨t, ht⟩ := v
  have : ∃ args h, Φ.gate ⟨t, ht⟩ = Gate.prod args h := by
    unfold IsProdGate at hv
    cases hg : Φ.gate ⟨t, ht⟩ with
    | prod args h => exact ⟨args, h, rfl⟩
    | _ => simp [hg, Gate.isProd] at hv
  obtain ⟨args, h, hg⟩ := this
  rw [Circuit.value]
  simp [hg, Circuit.prodInputs, Gate.prodArgs, List.map_map, Function.comp_def]


lemma value_var (Φ : Circuit R N K) (v : Fin Φ.size) (a : Fin N) (h : Φ.gate v = Gate.var a) :
    Φ.value v = X a := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value]
  simp [h]

lemma value_const (Φ : Circuit R N K) (v : Fin Φ.size) (c : R) (h : Φ.gate v = Gate.const c) :
    Φ.value v = C c := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value]
  simp [h]

lemma isInput_lt (Φ : Circuit R N K) {u v : Fin Φ.size} (h : Φ.IsInput u v) : u < v := by
  unfold IsInput inputs at h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
  exact w.isLt

lemma isPred_lt (Φ : Circuit R N K) {u v : Fin Φ.size} (h : Φ.IsPredecessor u v) : u < v := by
  induction h with
  | single h => exact Φ.isInput_lt h
  | tail _ h ih => exact lt_trans ih (Φ.isInput_lt h)

lemma isInput_term (Φ : Circuit R N K) (v : Fin Φ.size) (terms : List (R × Fin v.val))
    (h : Φ.gate v = Gate.sum terms) (e : R × Fin v.val) (he : e ∈ terms) :
    Φ.IsInput ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩ v := by
  unfold IsInput inputs
  rw [h]
  simp only [Gate.children, List.mem_map]
  exact ⟨e.2, ⟨e, he, rfl⟩, rfl⟩

lemma isInput_prod (Φ : Circuit R N K) {q u : Fin Φ.size} (h : u ∈ Φ.prodInputs q) :
    Φ.IsInput u q := by
  unfold IsInput inputs
  unfold prodInputs at h
  rw [List.mem_map] at h ⊢
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w, ?_, rfl⟩
  cases hg : Φ.gate q <;> simp_all [Gate.prodArgs, Gate.children]

/-- the decomposition property of Corollary B.2 (4) -/
def Good (Φ : Circuit R N K) (v : Fin Φ.size) : Prop :=
  ∃ lam : Fin Φ.size → R,
      (∀ q, lam q ≠ 0 → Φ.IsProdGate q ∧ (q = v ∨ Φ.IsPredecessor q v)) ∧
      (Φ.value v - ∑ q ∈ Φ.prodGates, lam q • Φ.value q).totalDegree ≤ 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        homogeneousComponent k (Φ.value v) =
          ∑ q ∈ Φ.prodGates, lam q • homogeneousComponent k (Φ.value q)

lemma good_of_deg (Φ : Circuit R N K) (v : Fin Φ.size) (h : (Φ.value v).totalDegree ≤ 1) :
    Φ.Good v := by
  refine ⟨fun _ => 0, by simp, by simpa using h, ?_⟩
  intro k hk
  simp only [zero_smul, Finset.sum_const_zero]
  exact homogeneousComponent_eq_zero _ _ (by omega)

lemma good_prod (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) : Φ.Good v := by
  classical
  have hmem : v ∈ Φ.prodGates := by simp [prodGates, hv]
  refine ⟨fun q => if q = v then 1 else 0, ?_, ?_, ?_⟩
  · intro q hq
    by_cases h : q = v
    · subst h; exact ⟨hv, Or.inl rfl⟩
    · simp [h] at hq
  · simp [Finset.sum_ite_eq', hmem]
  · intro k hk
    simp [Finset.sum_ite_eq', hmem]

lemma good_list (Φ : Circuit R N K) (v : Fin Φ.size) (hIH : ∀ u, u < v → Φ.Good u) :
    ∀ L : List (R × Fin v.val),
      (∀ e ∈ L, Φ.IsInput ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩ v) →
      ∃ lam : Fin Φ.size → R,
        (∀ q, lam q ≠ 0 → Φ.IsProdGate q ∧ (q = v ∨ Φ.IsPredecessor q v)) ∧
        ((L.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum -
            ∑ q ∈ Φ.prodGates, lam q • Φ.value q).totalDegree ≤ 1 ∧
        ∀ k : ℕ, 2 ≤ k →
          homogeneousComponent k
              (L.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum =
            ∑ q ∈ Φ.prodGates, lam q • homogeneousComponent k (Φ.value q) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    intro k hk
    simp
  | cons e L ih =>
    intro hL
    obtain ⟨lam2, h2s, h2d, h2k⟩ := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hin := hL e List.mem_cons_self
    obtain ⟨lam1, h1s, h1d, h1k⟩ := hIH _ (Φ.isInput_lt hin)
    refine ⟨fun q => e.1 * lam1 q + lam2 q, ?_, ?_, ?_⟩
    · intro q hq
      by_cases h1 : lam1 q = 0
      · have h2 : lam2 q ≠ 0 := by intro h; apply hq; simp [h1, h]
        exact h2s q h2
      · obtain ⟨hp, hq'⟩ := h1s q h1
        refine ⟨hp, ?_⟩
        rcases hq' with rfl | hq'
        · exact Or.inr (Relation.TransGen.single hin)
        · exact Or.inr (Relation.TransGen.tail hq' hin)
    · have : ∑ q ∈ Φ.prodGates, (e.1 * lam1 q + lam2 q) • Φ.value q =
          e.1 • ∑ q ∈ Φ.prodGates, lam1 q • Φ.value q +
            ∑ q ∈ Φ.prodGates, lam2 q • Φ.value q := by
        simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [List.map_cons, List.sum_cons, this]
      have h3 : e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩ +
            (L.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum -
          (e.1 • ∑ q ∈ Φ.prodGates, lam1 q • Φ.value q +
            ∑ q ∈ Φ.prodGates, lam2 q • Φ.value q) =
          e.1 • (Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩ -
            ∑ q ∈ Φ.prodGates, lam1 q • Φ.value q) +
          ((L.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum -
            ∑ q ∈ Φ.prodGates, lam2 q • Φ.value q) := by
        rw [smul_sub]; abel
      rw [h3]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ h2d)
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) h1d
    · intro k hk
      have : ∑ q ∈ Φ.prodGates, (e.1 * lam1 q + lam2 q) • homogeneousComponent k (Φ.value q) =
          e.1 • ∑ q ∈ Φ.prodGates, lam1 q • homogeneousComponent k (Φ.value q) +
            ∑ q ∈ Φ.prodGates, lam2 q • homogeneousComponent k (Φ.value q) := by
        simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [List.map_cons, List.sum_cons, this, map_add, map_smul, h1k k hk, h2k k hk]

lemma good_all (Φ : Circuit R N K) : ∀ v, Φ.Good v := by
  intro v
  induction' hv : v.val using Nat.strong_induction_on with n ih generalizing v
  have IH : ∀ u, u < v → Φ.Good u := fun u hu => ih u.val (hv ▸ hu) u rfl
  cases hg : Φ.gate v with
  | var a => exact Φ.good_of_deg v (by rw [Φ.value_var v a hg]; exact (isHomogeneous_X R a).totalDegree_le)
  | const c => exact Φ.good_of_deg v (by rw [Φ.value_const v c hg]; simp)
  | prod args h => exact Φ.good_prod v (by simp [IsProdGate, hg, Gate.isProd])
  | sum terms =>
    obtain ⟨lam, h1, h2, h3⟩ := Φ.good_list v IH terms (fun e he => Φ.isInput_term v terms hg e he)
    rw [← Φ.value_sum v terms hg] at h2 h3
    exact ⟨lam, h1, h2, h3⟩

end Circuit

end PartialHomog.Threshold

open PartialHomog.Threshold in
theorem solution {R : Type*} [CommRing R] {N K : ℕ} (Φ : Circuit R N K) :
    (∀ v : Fin Φ.size, ∀ terms : List (R × Fin v.val), Φ.gate v = Gate.sum terms →
      homogeneousComponent 1 (Φ.value v) =
        (terms.map fun e =>
          e.1 • homogeneousComponent 1 (Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩)).sum) ∧
    (∀ v : Fin Φ.size, Φ.IsProdGate v →
      homogeneousComponent 1 (Φ.value v) =
        ∑ j : Fin (Φ.prodInputs v).length,
          C (∏ l ∈ Finset.univ.erase j, constantCoeff (Φ.value (Φ.prodInputs v)[l])) *
            homogeneousComponent 1 (Φ.value (Φ.prodInputs v)[j])) ∧
    (∀ v : Fin Φ.size, Φ.IsProdGate v →
      homogeneousComponent 1 (Φ.value v) ∈
        Submodule.span R
          ((fun u => homogeneousComponent 1 (Φ.value u)) '' {u | u ∈ Φ.prodInputs v})) ∧
    (∀ v : Fin Φ.size, ∃ lam : Fin Φ.size → R,
      (∀ q, lam q ≠ 0 → Φ.IsProdGate q ∧ (q = v ∨ Φ.IsPredecessor q v)) ∧
      (Φ.value v - ∑ q ∈ Φ.prodGates, lam q • Φ.value q).totalDegree ≤ 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        homogeneousComponent k (Φ.value v) =
          ∑ q ∈ Φ.prodGates, lam q • homogeneousComponent k (Φ.value q)) ∧
    (∀ q : Fin Φ.size, Φ.IsProdGate q → ∀ u ∈ Φ.prodInputs q,
      partGe 2 (Φ.value u) ∈
        Submodule.span R
          ((fun q' => partGe 2 (Φ.value q')) '' {q' | Φ.IsProdGate q' ∧ q' < q})) := by
  have h2 : ∀ v : Fin Φ.size, Φ.IsProdGate v →
      homogeneousComponent 1 (Φ.value v) =
        ∑ j : Fin (Φ.prodInputs v).length,
          C (∏ l ∈ Finset.univ.erase j, constantCoeff (Φ.value (Φ.prodInputs v)[l])) *
            homogeneousComponent 1 (Φ.value (Φ.prodInputs v)[j]) := by
    intro v hv
    rw [Φ.value_prod v hv, hc1_listprod']
  refine ⟨?_, h2, ?_, fun v => Φ.good_all v, ?_⟩
  · intro v terms h
    rw [Φ.value_sum v terms h, map_list_sum, List.map_map]
    simp [Function.comp_def]
  · intro v hv
    rw [h2 v hv]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩)
  · intro q hq u hu
    obtain ⟨lam, hs, hd, hk⟩ := Φ.good_all u
    set D := Finset.univ.sup (fun w => (Φ.value w).totalDegree) with hD
    have hDle : ∀ w, (Φ.value w).totalDegree ≤ D := fun w =>
      Finset.le_sup (f := fun w => (Φ.value w).totalDegree) (Finset.mem_univ w)
    have hu_lt : u < q := Φ.isInput_lt (Φ.isInput_prod hu)
    rw [partGe_eq 2 D _ (hDle u)]
    have : ∑ i ∈ (Finset.range (D + 1)).filter (fun i => 2 ≤ i), homogeneousComponent i (Φ.value u)
        = ∑ q' ∈ Φ.prodGates, lam q' • partGe 2 (Φ.value q') := by
      rw [Finset.sum_congr rfl (fun i hi => hk i (Finset.mem_filter.mp hi).2)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [partGe_eq 2 D _ (hDle q'), Finset.smul_sum]
    rw [this]
    refine Submodule.sum_mem _ fun q' hq' => ?_
    by_cases h0 : lam q' = 0
    · simp [h0]
    · obtain ⟨hp, hpq⟩ := hs q' h0
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨q', ⟨hp, ?_⟩, rfl⟩)
      rcases hpq with rfl | hpq
      · exact hu_lt
      · exact lt_trans (Φ.isPred_lt hpq) hu_lt
