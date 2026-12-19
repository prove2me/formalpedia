-- Prove2me | solution 1 for ProperEqExtensive.Def28.ppad_small_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:51:36.418891+00:00
-- url     : https://prove2.me/submissions/50fe76c1-4b04-4aa9-b504-241f0871bc0e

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


/-! ### Size bounds -/

def Good (D M k : ℕ) (c : ℚ) : Prop := (∃ z : ℤ, c * (D : ℚ) ^ k = z) ∧ |c| ≤ (2 * (M : ℚ)) ^ k

section good
variable {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M)
include hD hM

lemma two_M : (1 : ℚ) ≤ 2 * (M : ℚ) := by
  have : (1 : ℚ) ≤ M := by exact_mod_cast hM
  linarith

lemma good_mono {k k' : ℕ} (h : k ≤ k') {c : ℚ} (hc : Good D M k c) : Good D M k' c := by
  obtain ⟨⟨z, hz⟩, hb⟩ := hc
  refine ⟨⟨z * D ^ (k' - k), ?_⟩, hb.trans (pow_le_pow_right₀ (two_M hD hM) h)⟩
  push_cast
  rw [← hz, mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

lemma good_zero (k : ℕ) : Good D M k 0 :=
  ⟨⟨0, by simp⟩, by simp only [abs_zero]; exact pow_nonneg (by linarith [two_M hD hM]) _⟩

lemma good_one (k : ℕ) : Good D M k 1 :=
  ⟨⟨D ^ k, by push_cast; ring⟩, by simp only [abs_one]; exact one_le_pow₀ (two_M hD hM)⟩

lemma good_add {k : ℕ} {c₁ c₂ : ℚ} (h₁ : Good D M k c₁) (h₂ : Good D M k c₂) :
    Good D M (k + 1) (c₁ + c₂) := by
  obtain ⟨⟨z₁, e₁⟩, b₁⟩ := h₁
  obtain ⟨⟨z₂, e₂⟩, b₂⟩ := h₂
  refine ⟨⟨(z₁ + z₂) * D, ?_⟩, ?_⟩
  · push_cast; rw [pow_succ, ← mul_assoc, add_mul, e₁, e₂]
  · have h2 := two_M hD hM
    have hp : (0 : ℚ) ≤ (2 * M) ^ k := pow_nonneg (by linarith) _
    calc |c₁ + c₂| ≤ |c₁| + |c₂| := abs_add_le _ _
      _ ≤ 2 * (2 * M) ^ k := by linarith
      _ ≤ (2 * M) ^ (k + 1) := by
        have hM2 : (2 : ℚ) ≤ 2 * M := by have : (1 : ℚ) ≤ M := by exact_mod_cast hM
                                         linarith
        rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hM2 hp]

lemma good_neg {k : ℕ} {c : ℚ} (h : Good D M k c) : Good D M k (-c) := by
  obtain ⟨⟨z, e⟩, b⟩ := h
  exact ⟨⟨-z, by push_cast; rw [neg_mul, e]⟩, by rwa [abs_neg]⟩

lemma good_sub {k : ℕ} {c₁ c₂ : ℚ} (h₁ : Good D M k c₁) (h₂ : Good D M k c₂) :
    Good D M (k + 1) (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact good_add hD hM h₁ (good_neg hD hM h₂)

lemma good_mulc {k : ℕ} {q c : ℚ} (hq : Good D M 1 q) (hc : Good D M k c) :
    Good D M (k + 1) (q * c) := by
  obtain ⟨⟨zq, eq⟩, bq⟩ := hq
  obtain ⟨⟨zc, ec⟩, bc⟩ := hc
  refine ⟨⟨zq * zc, ?_⟩, ?_⟩
  · push_cast; rw [← eq, ← ec, pow_succ', pow_one]; ring
  · rw [abs_mul, pow_succ']
    rw [pow_one] at bq
    exact mul_le_mul bq bc (abs_nonneg _) (by linarith [two_M hD hM])

lemma good_bounds {k : ℕ} {c : ℚ} (h : Good D M k c) :
    c.den ≤ D ^ k ∧ c.num.natAbs ≤ (2 * M) ^ k * D ^ k := by
  obtain ⟨⟨z, e⟩, b⟩ := h
  have hDk : 0 < D ^ k := pow_pos (by omega) _
  have hdvd : c.den ∣ D ^ k := by
    have hc : c = (z : ℚ) / ((D ^ k : ℕ) : ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hDk.ne')]; push_cast; exact e
    rw [hc]
    have := Rat.den_dvd z ((D ^ k : ℕ) : ℤ)
    rw [Rat.divInt_eq_div] at this
    push_cast at this ⊢
    exact_mod_cast this
  have hden : c.den ≤ D ^ k := Nat.le_of_dvd hDk hdvd
  refine ⟨hden, ?_⟩
  have h1 : (c.num.natAbs : ℚ) = |c| * c.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have h2 : (c.num.natAbs : ℚ) ≤ (2 * M) ^ k * D ^ k := by
    rw [h1]
    exact mul_le_mul b (by exact_mod_cast hden) (by positivity) (pow_nonneg (by linarith [two_M hD hM]) _)
  exact_mod_cast h2

end good

def GoodF {n : ℕ} (D M k : ℕ) (A : AF n) : Prop := (∀ i, Good D M k (A.1 i)) ∧ Good D M k A.2

lemma goodF_zero {n D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (k : ℕ) : GoodF D M k (0 : AF n) :=
  ⟨fun _ => good_zero hD hM k, good_zero hD hM k⟩

lemma goodF_mono {n D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) {k k' : ℕ} (h : k ≤ k') {A : AF n}
    (hA : GoodF D M k A) : GoodF D M k' A :=
  ⟨fun i => good_mono hD hM h (hA.1 i), good_mono hD hM h hA.2⟩

lemma goodF_add {n D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) {k : ℕ} {A B : AF n}
    (hA : GoodF D M k A) (hB : GoodF D M k B) : GoodF D M (k + 1) (A + B) :=
  ⟨fun i => good_add hD hM (hA.1 i) (hB.1 i), good_add hD hM hA.2 hB.2⟩

lemma goodF_sub {n D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) {k : ℕ} {A B : AF n}
    (hA : GoodF D M k A) (hB : GoodF D M k B) : GoodF D M (k + 1) (A - B) :=
  ⟨fun i => good_sub hD hM (hA.1 i) (hB.1 i), good_sub hD hM hA.2 hB.2⟩

lemma goodF_smul {n D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) {k : ℕ} {q : ℚ} {A : AF n}
    (hq : Good D M 1 q) (hA : GoodF D M k A) : GoodF D M (k + 1) (q • A) :=
  ⟨fun i => good_mulc hD hM hq (hA.1 i), good_mulc hD hM hq hA.2⟩

lemma good_const {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) {q : ℚ} (hdq : q.den ∣ D) (hmq : q.num.natAbs ≤ M) :
    Good D M 1 q := by
  obtain ⟨t, ht⟩ := hdq
  refine ⟨⟨q.num * t, ?_⟩, ?_⟩
  · rw [pow_one, ht]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  · rw [pow_one]
    have h1 : |q| ≤ (q.num.natAbs : ℚ) := by
      have e : (q.num.natAbs : ℚ) = |q| * q.den := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
      rw [e]
      have : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
      nlinarith [abs_nonneg q]
    have h2 : (q.num.natAbs : ℚ) ≤ M := by exact_mod_cast hmq
    have h3 : (M : ℚ) ≤ 2 * M := by have : (0 : ℚ) ≤ M := by positivity
                                    linarith
    linarith

theorem LV_good {n : ℕ} (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL) (xs : Fin n → ℝ)
    (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hDq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.den ∣ D)
    (hMq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.num.natAbs ≤ M) :
    ∀ j, GoodF D M (j + 1) ((LV C xs).getD j 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < C.gates.length
  · have hargs := (hW.1 j hj).2
    have hg : C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj
    have hmemj : C.gates[j] ∈ C.gates := List.getElem_mem hj
    rw [lstep C xs j _ hg hargs]
    have ihj : ∀ a, a < j → GoodF D M j ((LV C xs).getD a 0) := fun a ha =>
      goodF_mono hD hM (by omega) (ih a ha)
    have hconstLV : ∀ c q, C.gates[c]? = some (Gate.const q) → (LV C xs).getD c 0 = (0, q) :=
      fun c q hq => by rw [lstep C xs c _ hq (by simp [Gate.args])]; rfl
    have hconstG : ∀ c q, C.gates[c]? = some (Gate.const q) → Good D M 1 q :=
      fun c q hq => good_const hD hM (hDq q (List.mem_of_getElem? hq)) (hMq q (List.mem_of_getElem? hq))
    generalize hgj : C.gates[j] = g at hargs hmemj
    cases g with
    | input k =>
      simp only [linGate]
      split_ifs with hk
      · refine ⟨fun i => ?_, good_zero hD hM _⟩
        simp only [Pi.single_apply]
        split_ifs
        · exact good_one hD hM _
        · exact good_zero hD hM _
      · exact goodF_zero hD hM _
    | const q =>
      refine ⟨fun i => good_zero hD hM _, ?_⟩
      exact good_mono hD hM (by omega) (good_const hD hM (hDq q hmemj) (hMq q hmemj))
    | add a b =>
      exact goodF_add hD hM (ihj a (hargs a (by simp [Gate.args]))) (ihj b (hargs b (by simp [Gate.args])))
    | sub a b =>
      exact goodF_sub hD hM (ihj a (hargs a (by simp [Gate.args]))) (ihj b (hargs b (by simp [Gate.args])))
    | max a b =>
      simp only [linGate]
      split_ifs
      · exact goodF_mono hD hM (by omega) (ihj a (hargs a (by simp [Gate.args])))
      · exact goodF_mono hD hM (by omega) (ihj b (hargs b (by simp [Gate.args])))
    | min a b =>
      simp only [linGate]
      split_ifs
      · exact goodF_mono hD hM (by omega) (ihj a (hargs a (by simp [Gate.args])))
      · exact goodF_mono hD hM (by omega) (ihj b (hargs b (by simp [Gate.args])))
    | mul a b =>
      have ha := ihj a (hargs a (by simp [Gate.args]))
      have hb := ihj b (hargs b (by simp [Gate.args]))
      simp only [linGate]
      split_ifs with hA hB
      · rcases hPL j hj a b hgj with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [hconstLV a q hq]
          exact goodF_smul hD hM (hconstG a q hq) hb
        · rw [hconstLV b q hq]
          refine ⟨fun i => ?_, ?_⟩
          · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero]
            exact good_zero hD hM _
          · simp only [Prod.smul_snd, smul_eq_mul]
            rw [mul_comm]; exact good_mulc hD hM (hconstG b q hq) ha.2
      · rcases hPL j hj a b hgj with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact absurd (by rw [hconstLV a q hq]) hA
        · rw [hconstLV b q hq] at hB ⊢
          exact goodF_smul hD hM (hconstG b q hq) ha
      · exact goodF_zero hD hM _
  · have h2 : (LV C xs).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
      rw [LV_len]; omega
    rw [h2]; exact goodF_zero hD hM _

theorem ppad_small_fixed_point' (C : Circuit) (n : ℕ) (hS : C.HasShape n n) (hPL : C.IsPL)
    (hM : C.MapsCube n n) (D M : ℕ) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hDq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.den ∣ D)
    (hMq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.num.natAbs ≤ M) :
    ∃ x : Fin n → ℚ, (fun k => (x k : ℝ)) ∈ cube n ∧
      C.toFun n (fun k => (x k : ℝ)) = (fun k => (x k : ℝ)) ∧
      ∀ k, (x k).num.natAbs ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n ∧
        (x k).den ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n := by
  have hD1 : 1 ≤ D := hD
  obtain ⟨xs, hxs, hfix⟩ := AGT.brouwer_fixed_point (E := Fin n → ℝ) (K := cube n)
    (by rw [cube_eq]; exact convex_Icc _ _) (by rw [cube_eq]; exact isCompact_Icc)
    ⟨0, fun k => by simp⟩ (C.toFun n) (Sec22.circuit_continuous C n n).continuousOn
    (fun x hx => hM x hx)
  set L := LV C xs
  set K := C.gates.length + 2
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
  -- size bounds of the rows
  have hLall : ∀ a, GoodF D M (C.gates.length + 1) (L.getD a 0) := by
    intro a
    by_cases ha : a < C.gates.length
    · exact goodF_mono hD1 hM1 (by omega) (LV_good C hS.1 hPL xs D M hD1 hM1 hDq hMq a)
    · have : L.getD a 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
        rw [LV_len]; omega
      rw [this]; exact goodF_zero hD1 hM1 _
  have hsingle : ∀ (k : Fin n) (i : Fin n) (m : ℕ), Good D M m ((Pi.single k (1 : ℚ) : Fin n → ℚ) i) := by
    intro k i m
    simp only [Pi.single_apply]
    split_ifs
    · exact good_one hD1 hM1 _
    · exact good_zero hD1 hM1 _
  have hRgood : ∀ r ∈ R, GoodF D M K r := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨g, -, hg⟩ := List.mem_flatMap.1 h
      cases g <;> simp only [rowOf, List.not_mem_nil] at hg
      all_goals
        split_ifs at hg
        all_goals
          rw [List.mem_singleton] at hg; subst hg
          exact goodF_sub hD1 hM1 (hLall _) (hLall _) |> fun hh =>
            ⟨fun i => by simpa [geRow] using (hh.1 i), by
              simpa [geRow] using good_sub hD1 hM1 (hLall _).2 (hLall _).2⟩
    · obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have hO := hLall (C.outs.getD (k : ℕ) 0)
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨fun i => good_sub hD1 hM1 (hO.1 i) (hsingle k i _),
          good_mono hD1 hM1 (by omega) (good_neg hD1 hM1 hO.2)⟩
      · exact ⟨fun i => good_sub hD1 hM1 (hsingle k i _) (hO.1 i), good_mono hD1 hM1 (by omega) hO.2⟩
      · exact ⟨fun i => good_neg hD1 hM1 (hsingle k i _), good_zero hD1 hM1 _⟩
      · exact ⟨fun i => hsingle k i _, good_one hD1 hM1 _⟩
  -- apply the small rational feasible point lemma
  set B : ℕ := (2 * M) ^ K * D ^ K
  have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hentry : ∀ c : ℚ, Good D M K c → c.num.natAbs ≤ B ∧ c.den ≤ B := by
    intro c hc
    obtain ⟨h1, h2⟩ := good_bounds hD1 hM1 hc
    refine ⟨h2, h1.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let A : Matrix (Fin R.length) (Fin n) ℚ := Matrix.of (fun i j => (R.get i).1 j)
  let bvec : Fin R.length → ℚ := fun i => (R.get i).2
  have hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := fun i j =>
    hentry _ ((hRgood _ (List.get_mem R i)).1 j)
  have hb : ∀ i, (bvec i).num.natAbs ≤ B ∧ (bvec i).den ≤ B := fun i =>
    hentry _ (hRgood _ (List.get_mem R i)).2
  have hne' : ∃ x : Fin n → ℝ, Matrix.mulVec (A.map (fun z : ℚ => (z : ℝ))) x ≤ fun i => (bvec i : ℝ) := by
    refine ⟨xs, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, bvec, Matrix.of_apply]
    exact hR _ (List.get_mem R i)
  obtain ⟨w, hw, hwb⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℝ) A bvec hB hA hb hne'
  have hwR : ∀ r ∈ R, satR r (fun k => (w k : ℝ)) := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    have h1 := hw i
    simp only [Matrix.mulVec, dotProduct, A, bvec, Matrix.of_apply] at h1
    have := (Rat.cast_le (K := ℝ)).2 h1
    simpa [satR] using this
  have hwreg := region C hS.1 hPL xs (fun k => (w k : ℝ))
    (fun r hr => hwR r (List.mem_append_left _ hr))
  have hwfix := (fixRows_iff C L _).1 (fun r hr => hwR r (List.mem_append_right _ hr))
  refine ⟨w, fun k => ⟨(hwfix k).2.1, (hwfix k).2.2⟩, ?_, fun k => ?_⟩
  · funext k
    simp only [Circuit.toFun, Circuit.outVal]
    rw [hwreg]
    exact (hwfix k).1
  · have := hwb k
    simp only [Fintype.card_fin] at this
    exact this

end ProperEqExtensive.Def28

open ProperEqExtensive in
theorem solution (C : Circuit) (n : ℕ) (hS : C.HasShape n n) (hPL : C.IsPL)
    (hM : C.MapsCube n n) (D M : ℕ) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hDq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.den ∣ D)
    (hMq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.num.natAbs ≤ M) :
    ∃ x : Fin n → ℚ, (fun k => (x k : ℝ)) ∈ cube n ∧
      C.toFun n (fun k => (x k : ℝ)) = (fun k => (x k : ℝ)) ∧
      ∀ k, (x k).num.natAbs ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n ∧
        (x k).den ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n :=
  ProperEqExtensive.Def28.ppad_small_fixed_point' C n hS hPL hM D M hD hM1 hDq hMq
