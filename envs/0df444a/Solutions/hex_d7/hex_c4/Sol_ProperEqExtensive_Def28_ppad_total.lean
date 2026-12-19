-- Prove2me | solution 1 for ProperEqExtensive.Def28.ppad_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:22:10.144318+00:00
-- url     : https://prove2.me/submissions/c383d49a-22dd-4bbf-a7da-e1f1c417b8cd

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point
import Theorems.hex_2a.hex_3a.Thm_ProperEqExtensive_Sec22_circuit_continuous
import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible

namespace ProperEqExtensive.Def28

open ProperEqExtensive Classical

theorem ml_foldl_len {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih => simp [List.foldl_cons, ih]; omega

theorem ml_foldl_prefix {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    ∃ r, l.foldl (fun vals g => vals ++ [f vals g]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [f acc g])
    exact ⟨[f acc g] ++ r, by simp [List.foldl_cons, hr]⟩

theorem ml_foldl_get {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α)
    (j : ℕ) (hj : j < l.length) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc)[acc.length + j]? =
      some (f ((l.foldl (fun vals g => vals ++ [f vals g]) acc).take (acc.length + j)) l[j]) := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons g l ih =>
    cases j with
    | zero =>
      obtain ⟨r, hr⟩ := ml_foldl_prefix f l (acc ++ [f acc g])
      rw [List.foldl_cons, hr]
      simp
    | succ j =>
      have := ih (acc ++ [f acc g]) j (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      have e : acc.length + (j + 1) = acc.length + 1 + j := by omega
      rw [List.foldl_cons, e, this]
      simp

theorem ml_values_get (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (C.values inp)[j]? = some (C.gates[j].eval inp ((C.values inp).take j)) := by
  have := ml_foldl_get (fun vals g => Gate.eval inp vals g) C.gates [] j hj
  simpa [Circuit.values] using this

theorem ml_supports_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.supports[j]? = some (C.gates[j].supp (C.supports.take j)) := by
  have := ml_foldl_get (fun acc g => Gate.supp acc g) C.gates [] j hj
  simpa [Circuit.supports] using this

theorem ml_vstep (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (C.values inp).getD j 0 = g.eval inp (C.values inp) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_values_get C inp j hj, hgj]
  cases g <;> simp_all [Gate.eval, Gate.args, List.getD_eq_getElem?_getD]

theorem ml_sstep (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.supports.getD j ∅ = g.supp C.supports := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_supports_get C j hj, hgj]
  cases g <;> simp_all [Gate.supp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]


theorem rat_feasible {k : ℕ} (L : List ((Fin k → ℚ) × ℚ))
    (hne : ∃ x : Fin k → ℝ, ∀ r ∈ L, ∑ j, (r.1 j : ℝ) * x j ≤ (r.2 : ℝ)) :
    ∃ w : Fin k → ℚ, ∀ r ∈ L, r.1 ⬝ᵥ w ≤ r.2 := by
  let A : Matrix (Fin L.length) (Fin k) ℚ := Matrix.of (fun i j => (L.get i).1 j)
  let b : Fin L.length → ℚ := fun i => (L.get i).2
  let B : ℕ := 1 + ∑ i, ((∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den)
  have hB : 1 ≤ B := Nat.le_add_right 1 _
  have hle : ∀ i, (∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den ≤ B := by
    intro i
    have h : (∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den ≤
        ∑ i, ((∑ j, ((A i j).num.natAbs + (A i j).den)) + (b i).num.natAbs + (b i).den) :=
      Finset.single_le_sum (f := fun i => (∑ j, ((A i j).num.natAbs + (A i j).den)) +
        (b i).num.natAbs + (b i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h.trans (Nat.le_add_left _ _)
  have hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := by
    intro i j
    have h1 := hle i
    have h2 : (A i j).num.natAbs + (A i j).den ≤ ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun j => (A i j).num.natAbs + (A i j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B := by
    intro i
    have h1 := hle i
    omega
  obtain ⟨x, hx⟩ := hne
  have hne' : ∃ x : Fin k → ℝ, Matrix.mulVec (A.map (fun z : ℚ => (z : ℝ))) x ≤ fun i => (b i : ℝ) := by
    refine ⟨x, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, b, Matrix.of_apply]
    exact hx _ (List.get_mem L i)
  obtain ⟨q, hq, -⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℝ) A b hB hA hb hne'
  refine ⟨q, fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  have := hq i
  simpa [Matrix.mulVec, A, b] using this

lemma cube_eq (n : ℕ) : cube n = Set.Icc (0 : Fin n → ℝ) 1 := by
  ext x; simp [cube, Set.mem_Icc, Pi.le_def, forall_and]

abbrev AF (n : ℕ) := (Fin n → ℚ) × ℚ

def evalAF {n : ℕ} (A : AF n) (x : Fin n → ℝ) : ℝ := ∑ j, (A.1 j : ℝ) * x j + (A.2 : ℝ)

def satR {n : ℕ} (r : AF n) (x : Fin n → ℝ) : Prop := ∑ j, (r.1 j : ℝ) * x j ≤ (r.2 : ℝ)

lemma evalAF_add {n : ℕ} (A B : AF n) (x : Fin n → ℝ) : evalAF (A + B) x = evalAF A x + evalAF B x := by
  simp [evalAF, add_mul, Finset.sum_add_distrib]; ring

lemma evalAF_sub {n : ℕ} (A B : AF n) (x : Fin n → ℝ) : evalAF (A - B) x = evalAF A x - evalAF B x := by
  simp [evalAF, sub_mul, Finset.sum_sub_distrib]; ring

lemma evalAF_smul {n : ℕ} (q : ℚ) (A : AF n) (x : Fin n → ℝ) : evalAF (q • A) x = q * evalAF A x := by
  simp [evalAF, mul_add, Finset.mul_sum, mul_assoc]

lemma evalAF_zero {n : ℕ} (x : Fin n → ℝ) : evalAF (0 : AF n) x = 0 := by simp [evalAF]

lemma evalAF_const {n : ℕ} (A : AF n) (h : A.1 = 0) (x : Fin n → ℝ) : evalAF A x = A.2 := by
  simp [evalAF, h]

lemma sum_single {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    ∑ j, (((Pi.single k (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℝ) * x j = x k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma evalAF_single {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    evalAF ((Pi.single k 1, 0) : AF n) x = x k := by
  simp only [evalAF, sum_single, Rat.cast_zero, add_zero]

/-- the row `B ≤ A` -/
def geRow {n : ℕ} (A B : AF n) : AF n := (B.1 - A.1, A.2 - B.2)

lemma satR_geRow {n : ℕ} (A B : AF n) (x : Fin n → ℝ) :
    satR (geRow A B) x ↔ evalAF B x ≤ evalAF A x := by
  simp only [satR, geRow, evalAF, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

noncomputable def linGate {n : ℕ} (xs : Fin n → ℝ) (prev : List (AF n)) : Gate → AF n
  | .input k => if h : k < n then (Pi.single ⟨k, h⟩ 1, 0) else 0
  | .const q => (0, q)
  | .add a b => prev.getD a 0 + prev.getD b 0
  | .sub a b => prev.getD a 0 - prev.getD b 0
  | .mul a b => if (prev.getD a 0).1 = 0 then (prev.getD a 0).2 • prev.getD b 0
      else if (prev.getD b 0).1 = 0 then (prev.getD b 0).2 • prev.getD a 0 else 0
  | .max a b => if evalAF (prev.getD b 0) xs ≤ evalAF (prev.getD a 0) xs then prev.getD a 0
      else prev.getD b 0
  | .min a b => if evalAF (prev.getD a 0) xs ≤ evalAF (prev.getD b 0) xs then prev.getD a 0
      else prev.getD b 0

noncomputable def LV {n : ℕ} (C : Circuit) (xs : Fin n → ℝ) : List (AF n) :=
  C.gates.foldl (fun acc g => acc ++ [linGate xs acc g]) []

noncomputable def rowOf {n : ℕ} (xs : Fin n → ℝ) (L : List (AF n)) : Gate → List (AF n)
  | .max a b => if evalAF (L.getD b 0) xs ≤ evalAF (L.getD a 0) xs then [geRow (L.getD a 0) (L.getD b 0)]
      else [geRow (L.getD b 0) (L.getD a 0)]
  | .min a b => if evalAF (L.getD a 0) xs ≤ evalAF (L.getD b 0) xs then [geRow (L.getD b 0) (L.getD a 0)]
      else [geRow (L.getD a 0) (L.getD b 0)]
  | _ => []

lemma LV_len {n : ℕ} (C : Circuit) (xs : Fin n → ℝ) : (LV C xs).length = C.gates.length := by
  have := ml_foldl_len (fun acc g => linGate xs acc g) C.gates []
  simpa [LV] using this

lemma getD_take_lt {α : Type} (l : List α) (d : α) (a j : ℕ) (h : a < j) :
    (l.take j).getD a d = l.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

lemma linGate_take {n : ℕ} (xs : Fin n → ℝ) (l : List (AF n)) (j : ℕ) (g : Gate)
    (h : ∀ a ∈ g.args, a < j) : linGate xs (l.take j) g = linGate xs l g := by
  cases g with
  | input k => rfl
  | const q => rfl
  | add a b | sub a b | mul a b | max a b | min a b =>
    have ha : a < j := h a (by simp [Gate.args])
    have hb : b < j := h b (by simp [Gate.args])
    simp only [linGate, getD_take_lt _ _ _ _ ha, getD_take_lt _ _ _ _ hb]

lemma LV_get {n : ℕ} (C : Circuit) (xs : Fin n → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (LV C xs)[j]? = some (linGate xs ((LV C xs).take j) C.gates[j]) := by
  have := ml_foldl_get (fun acc g => linGate xs acc g) C.gates [] j hj
  simpa [LV] using this

lemma lstep {n : ℕ} (C : Circuit) (xs : Fin n → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (LV C xs).getD j 0 = linGate xs (LV C xs) g := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, LV_get C xs j hj, hgj, Option.getD_some, linGate_take _ _ _ _ ha]

theorem region {n : ℕ} (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL) (xs x : Fin n → ℝ)
    (hx : ∀ r ∈ C.gates.flatMap (rowOf xs (LV C xs)), satR r x) :
    ∀ j, (C.values (Circuit.extend x)).getD j 0 = evalAF ((LV C xs).getD j 0) x := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < C.gates.length
  · have hargs := (hW.1 j hj).2
    have hg : C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj
    have hrow : ∀ r ∈ rowOf xs (LV C xs) C.gates[j], satR r x := fun r hr =>
      hx r (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hr⟩)
    rw [ml_vstep C _ j _ hg hargs, lstep C xs j _ hg hargs]
    generalize hgj : C.gates[j] = g at hargs hrow
    cases g with
    | input k =>
      simp only [Gate.eval, linGate, Circuit.extend]
      by_cases hk : k < n
      · simp only [hk, dite_true]; rw [evalAF_single]
      · simp only [hk, dite_false]; rw [evalAF_zero]
    | const q => simp [Gate.eval, linGate, evalAF]
    | add a b =>
      have ha : a < j := hargs a (by simp [Gate.args])
      have hb : b < j := hargs b (by simp [Gate.args])
      simp only [Gate.eval, linGate, evalAF_add]
      rw [ih a ha, ih b hb]
    | sub a b =>
      have ha : a < j := hargs a (by simp [Gate.args])
      have hb : b < j := hargs b (by simp [Gate.args])
      simp only [Gate.eval, linGate, evalAF_sub]
      rw [ih a ha, ih b hb]
    | mul a b =>
      have ha : a < j := hargs a (by simp [Gate.args])
      have hb : b < j := hargs b (by simp [Gate.args])
      simp only [Gate.eval, linGate]
      rw [ih a ha, ih b hb]
      by_cases hA : ((LV C xs).getD a 0).1 = 0
      · rw [if_pos hA, evalAF_smul, evalAF_const _ hA]
      · have hB : ((LV C xs).getD b 0).1 = 0 := by
          rcases hPL j hj a b hgj with ⟨q, hq⟩ | ⟨q, hq⟩
          · exfalso; apply hA
            rw [lstep C xs a _ hq (by simp [Gate.args])]; rfl
          · rw [lstep C xs b _ hq (by simp [Gate.args])]; rfl
        rw [if_neg hA, if_pos hB, evalAF_smul, evalAF_const _ hB, mul_comm]
    | max a b =>
      have ha : a < j := hargs a (by simp [Gate.args])
      have hb : b < j := hargs b (by simp [Gate.args])
      simp only [Gate.eval, linGate]
      rw [ih a ha, ih b hb]
      simp only [rowOf] at hrow
      split_ifs at hrow ⊢ with hc
      · have := (satR_geRow _ _ x).1 (hrow _ (List.mem_singleton_self _))
        exact max_eq_left this
      · have := (satR_geRow _ _ x).1 (hrow _ (List.mem_singleton_self _))
        exact max_eq_right this
    | min a b =>
      have ha : a < j := hargs a (by simp [Gate.args])
      have hb : b < j := hargs b (by simp [Gate.args])
      simp only [Gate.eval, linGate]
      rw [ih a ha, ih b hb]
      simp only [rowOf] at hrow
      split_ifs at hrow ⊢ with hc
      · have := (satR_geRow _ _ x).1 (hrow _ (List.mem_singleton_self _))
        exact min_eq_left this
      · have := (satR_geRow _ _ x).1 (hrow _ (List.mem_singleton_self _))
        exact min_eq_right this
  · have h1 : (C.values (Circuit.extend x)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
      have := ml_foldl_len (fun vals g => Gate.eval (Circuit.extend x) vals g) C.gates []
      simp only [Circuit.values]; rw [this]; simp; omega
    have h2 : (LV C xs).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
      rw [LV_len]; omega
    rw [h1, h2, evalAF_zero]

lemma rowOf_xs {n : ℕ} (xs : Fin n → ℝ) (L : List (AF n)) (g : Gate) :
    ∀ r ∈ rowOf xs L g, satR r xs := by
  intro r hr
  cases g <;> simp only [rowOf, List.not_mem_nil] at hr
  all_goals
    split_ifs at hr with hc
    all_goals
      rw [List.mem_singleton] at hr; subst hr; rw [satR_geRow]
      first | exact hc | exact (not_le.1 hc).le

def fixRows {n : ℕ} (C : Circuit) (L : List (AF n)) : List (AF n) :=
  (List.finRange n).flatMap fun k : Fin n =>
    [((L.getD (C.outs.getD (k : ℕ) 0) 0).1 - Pi.single k 1, -(L.getD (C.outs.getD (k : ℕ) 0) 0).2),
     (Pi.single k 1 - (L.getD (C.outs.getD (k : ℕ) 0) 0).1, (L.getD (C.outs.getD (k : ℕ) 0) 0).2),
     (-Pi.single k 1, 0), (Pi.single k 1, 1)]

lemma satR1 {n : ℕ} (O : AF n) (k : Fin n) (x : Fin n → ℝ) :
    satR (O.1 - Pi.single k 1, -O.2) x ↔ evalAF O x ≤ x k := by
  unfold satR evalAF
  simp only [Pi.sub_apply, Rat.cast_sub, Rat.cast_neg, sub_mul, Finset.sum_sub_distrib, sum_single]
  constructor <;> intro h <;> linarith

lemma satR2 {n : ℕ} (O : AF n) (k : Fin n) (x : Fin n → ℝ) :
    satR (Pi.single k 1 - O.1, O.2) x ↔ x k ≤ evalAF O x := by
  unfold satR evalAF
  simp only [Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_single]
  constructor <;> intro h <;> linarith

lemma satR3 {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    satR ((-Pi.single k 1, 0) : AF n) x ↔ 0 ≤ x k := by
  unfold satR
  simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, sum_single, Rat.cast_zero]
  constructor <;> intro h <;> linarith

lemma satR4 {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    satR ((Pi.single k 1, 1) : AF n) x ↔ x k ≤ 1 := by
  unfold satR
  simp only [sum_single, Rat.cast_one]

lemma fixRows_iff {n : ℕ} (C : Circuit) (L : List (AF n)) (x : Fin n → ℝ) :
    (∀ r ∈ fixRows C L, satR r x) ↔
      ∀ k : Fin n, evalAF (L.getD (C.outs.getD k 0) 0) x = x k ∧ 0 ≤ x k ∧ x k ≤ 1 := by
  constructor
  · intro h k
    have hk : ∀ r ∈ [((L.getD (C.outs.getD (k : ℕ) 0) 0).1 - Pi.single k 1,
        -(L.getD (C.outs.getD (k : ℕ) 0) 0).2),
       (Pi.single k 1 - (L.getD (C.outs.getD (k : ℕ) 0) 0).1, (L.getD (C.outs.getD (k : ℕ) 0) 0).2),
       (-Pi.single k 1, 0), (Pi.single k 1, 1)], satR r x :=
      fun r hr => h r (List.mem_flatMap.2 ⟨k, List.mem_finRange k, hr⟩)
    set O := L.getD (C.outs.getD (k : ℕ) 0) 0
    have h1 := (satR1 O k x).1 (hk (O.1 - Pi.single k 1, -O.2) (by simp))
    have h2 := (satR2 O k x).1 (hk (Pi.single k 1 - O.1, O.2) (by simp))
    have h3 := (satR3 k x).1 (hk (-Pi.single k 1, 0) (by simp))
    have h4 := (satR4 k x).1 (hk (Pi.single k 1, 1) (by simp))
    exact ⟨le_antisymm h1 h2, h3, h4⟩
  · intro h r hr
    obtain ⟨k, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨e, h0, h1⟩ := h k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (satR1 _ k x).2 e.le
    · exact (satR2 _ k x).2 e.ge
    · exact (satR3 k x).2 h0
    · exact (satR4 k x).2 h1

theorem ppad_total' : ppadProblem.Total := by
  intro c
  by_cases hc : ∃ (C : Circuit) (n : ℕ), C.HasShape n n ∧ C.IsPL ∧ C.MapsCube n n ∧
      c = encNat n ++ encCircuit C
  · obtain ⟨C, n, hS, hPL, hM, rfl⟩ := hc
    obtain ⟨xs, hxs, hfix⟩ := AGT.brouwer_fixed_point (E := Fin n → ℝ) (K := cube n)
      (by rw [cube_eq]; exact convex_Icc _ _) (by rw [cube_eq]; exact isCompact_Icc)
      ⟨0, fun k => by simp⟩ (C.toFun n) (Sec22.circuit_continuous C n n).continuousOn
      (fun x hx => hM x hx)
    set L := LV C xs
    let R := C.gates.flatMap (rowOf xs L) ++ fixRows C L
    have hreg : ∀ r ∈ C.gates.flatMap (rowOf xs L), satR r xs := by
      intro r hr
      obtain ⟨g, -, hg⟩ := List.mem_flatMap.1 hr
      exact rowOf_xs xs L g r hg
    have hval := region C hS.1 hPL xs xs hreg
    have hR : ∀ r ∈ R, satR r xs := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hreg r h
      · refine ((fixRows_iff C L xs).2 fun k => ⟨?_, (hxs k).1, (hxs k).2⟩) r h
        rw [← hval]
        exact congrFun hfix k
    obtain ⟨w, hw⟩ := rat_feasible R ⟨xs, hR⟩
    have hwR : ∀ r ∈ R, satR r (fun k => (w k : ℝ)) := by
      intro r hr
      have := (Rat.cast_le (K := ℝ)).2 (hw r hr)
      simpa [satR, dotProduct] using this
    have hwreg := region C hS.1 hPL xs (fun k => (w k : ℝ))
      (fun r hr => hwR r (List.mem_append_left _ hr))
    have hwfix := (fixRows_iff C L _).1 (fun r hr => hwR r (List.mem_append_right _ hr))
    refine ⟨encRatVec w, Or.inr ⟨C, n, hS, hPL, hM, rfl, w, rfl,
      fun k => ⟨(hwfix k).2.1, (hwfix k).2.2⟩, ?_⟩⟩
    funext k
    simp only [Circuit.toFun, Circuit.outVal]
    rw [hwreg]
    exact (hwfix k).1
  · exact ⟨[], Or.inl hc⟩

end ProperEqExtensive.Def28

open ProperEqExtensive in
theorem solution : ppadProblem.Total := ProperEqExtensive.Def28.ppad_total'
