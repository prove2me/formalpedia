-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:13:28.307484+00:00
-- url     : https://prove2.me/submissions/23f1cf53-497c-4c25-b5ef-a5bc346692dc

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

open FTOneShotEnt

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Infl

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Pauli products -/

def IsSign (c : ℂ) : Prop := c = 1 ∨ c = -1

theorem IsSign.mul {a b : ℂ} (ha : IsSign a) (hb : IsSign b) : IsSign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [IsSign]

theorem isSign_one : IsSign 1 := Or.inl rfl

theorem isSign_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsSign (f i)) :
    IsSign (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isSign_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tensorOp_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext i j
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib]

theorem tensorOp_smul (c : V → ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (fun v => c v • A v) = (∏ v, c v) • tensorOp A := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

def psign (P Q : Pauli) : ℂ := if P.2 = 1 ∧ Q.1 = 1 then -1 else 1

theorem psign_isSign (P Q : Pauli) : IsSign (psign P Q) := by
  unfold psign IsSign; split_ifs <;> simp

theorem pmat_mul (P Q : Pauli) : P.mat * Q.mat = psign P Q • (P + Q).mat := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, psign, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem pauliOp_mul (P Q : V → Pauli) :
    pauliOp P * pauliOp Q = (∏ v, psign (P v) (Q v)) • pauliOp (P + Q) := by
  unfold pauliOp
  rw [tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext v
  rw [pmat_mul]; rfl

theorem pauliOp_zero : pauliOp (0 : V → Pauli) = 1 := by
  ext i j
  simp only [pauliOp, tensorOp, Matrix.of_apply, Matrix.one_apply]
  have h0 : ∀ v, ((0 : V → Pauli) v).mat = 1 := by
    intro v; simp [Pauli.mat]
  simp only [h0, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

/-! ## Noisy Kraus products over lists of layers -/

noncomputable def KR (Ls : List (List (Gate V))) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2)
    (x : Record) : Op V :=
  ((List.range Ls.length).map fun s => pauliOp (f s) * layerKraus (Ls.getD s []) x (y s)).reverse.prod

theorem KR_nil (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2) (x : Record) :
    KR ([] : List (List (Gate V))) f y x = 1 := by
  simp [KR]

theorem KR_cons (L : List (Gate V)) (Ls : List (List (Gate V))) (f : ℕ → V → Pauli)
    (y : ℕ → V → Fin 2) (x : Record) :
    KR (L :: Ls) f y x = KR Ls (fun s => f (s + 1)) (fun s => y (s + 1)) x *
      (pauliOp (f 0) * layerKraus L x (y 0)) := by
  simp only [KR, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem KR_append (A B : List (List (Gate V))) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2)
    (x : Record) :
    KR (A ++ B) f y x =
      KR B (fun s => f (s + A.length)) (fun s => y (s + A.length)) x * KR A f y x := by
  induction A generalizing f y with
  | nil => simp [KR_nil]
  | cons L A ih =>
    rw [List.cons_append, KR_cons, ih, KR_cons, mul_assoc]
    simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem layerKraus_idle (x : Record) (y : V → Fin 2) : layerKraus (idleLayer V) x y = 1 := by
  unfold layerKraus idleLayer
  rw [List.map_map]
  have : (Gate.kraus x y ∘ Gate.idle : V → Op V) = fun _ => 1 := by
    funext q; rfl
  rw [this]
  simp

theorem KR_idle (g : ℕ) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2) (x : Record) :
    KR (List.replicate g (idleLayer V)) f y x =
      ((List.range g).map fun s => pauliOp (f s)).reverse.prod := by
  unfold KR
  rw [List.length_replicate]
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_replicate, layerKraus_idle,
    mul_one]

theorem prodP (g : ℕ) (f : ℕ → V → Pauli) :
    ∃ c, IsSign c ∧ ((List.range g).map fun s => pauliOp (f s)).reverse.prod =
      c • pauliOp (∑ s ∈ Finset.range g, f s) := by
  induction g with
  | zero => exact ⟨1, isSign_one, by simp [pauliOp_zero]⟩
  | succ g ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * ∏ v, psign (f g v) ((∑ s ∈ Finset.range g, f s) v), hc.mul
      (isSign_prod _ _ fun v _ => psign_isSign _ _), ?_⟩
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append, h]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [Matrix.mul_smul, pauliOp_mul, smul_smul, Finset.sum_range_succ, add_comm (f g)]

theorem KR_run (L : List (Gate V)) (g : ℕ) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2) (x : Record) :
    ∃ c, IsSign c ∧ KR (L :: List.replicate g (idleLayer V)) f y x =
      c • (pauliOp (∑ s ∈ Finset.range (g + 1), f s) * layerKraus L x (y 0)) := by
  rw [KR_cons, KR_idle]
  obtain ⟨c, hc, h⟩ := prodP g (fun s => f (s + 1))
  refine ⟨c * ∏ v, psign ((∑ s ∈ Finset.range g, f (s + 1)) v) (f 0 v), hc.mul
    (isSign_prod _ _ fun v _ => psign_isSign _ _), ?_⟩
  rw [h, Matrix.smul_mul, ← Matrix.mul_assoc, pauliOp_mul, Matrix.smul_mul, smul_smul,
    Finset.sum_range_succ', add_comm]

/-! ## Layers with idle gaps -/

/-- the inflated layer list: each layer followed by its gap of idle layers -/
noncomputable def expand (LG : List (List (Gate V) × ℕ)) : List (List (Gate V)) :=
  LG.flatMap fun p => p.1 :: List.replicate p.2 (idleLayer V)

def base (LG : List (List (Gate V) × ℕ)) : List (List (Gate V)) := LG.map Prod.fst

/-- the position of layer `t` in the inflated list -/
def start : List (List (Gate V) × ℕ) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | p :: LG, t + 1 => 1 + p.2 + start LG t

def runLen (LG : List (List (Gate V) × ℕ)) (t : ℕ) : ℕ := 1 + (LG.getD t ([], 0)).2

theorem expand_cons (p : List (Gate V) × ℕ) (LG : List (List (Gate V) × ℕ)) :
    expand (p :: LG) = (p.1 :: List.replicate p.2 (idleLayer V)) ++ expand LG := by
  simp [expand]

theorem base_cons (p : List (Gate V) × ℕ) (LG : List (List (Gate V) × ℕ)) :
    base (p :: LG) = p.1 :: base LG := rfl

theorem KR_inflate (LG : List (List (Gate V) × ℕ)) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2)
    (x : Record) :
    ∃ c, IsSign c ∧ KR (expand LG) f y x =
      c • KR (base LG) (fun t => ∑ s ∈ Finset.range (runLen LG t), f (start LG t + s))
        (fun t => y (start LG t)) x := by
  induction LG generalizing f y with
  | nil => exact ⟨1, isSign_one, by simp [expand, base, KR_nil]⟩
  | cons p LG ih =>
    rw [expand_cons, KR_append]
    obtain ⟨c₁, hc₁, h₁⟩ := ih (fun s => f (s + (p.1 :: List.replicate p.2 (idleLayer V)).length))
      (fun s => y (s + (p.1 :: List.replicate p.2 (idleLayer V)).length))
    obtain ⟨c₂, hc₂, h₂⟩ := KR_run p.1 p.2 f y x
    refine ⟨c₁ * c₂, hc₁.mul hc₂, ?_⟩
    have hF : (fun t => ∑ s ∈ Finset.range (runLen LG t),
        f (start LG t + s + (p.1 :: List.replicate p.2 (idleLayer V)).length)) =
        (fun t => ∑ s ∈ Finset.range (runLen (p :: LG) (t + 1)), f (start (p :: LG) (t + 1) + s)) := by
      funext t
      have e1 : runLen (p :: LG) (t + 1) = runLen LG t := by simp [runLen]
      have e2 : start (p :: LG) (t + 1) = 1 + p.2 + start LG t := rfl
      rw [e1, e2]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [List.length_cons, List.length_replicate]
      congr 1; ring
    have hY : (fun t => y (start LG t + (p.1 :: List.replicate p.2 (idleLayer V)).length)) =
        (fun t => y (start (p :: LG) (t + 1))) := by
      funext t
      have e2 : start (p :: LG) (t + 1) = 1 + p.2 + start LG t := rfl
      rw [e2]
      simp only [List.length_cons, List.length_replicate]
      congr 1; ring
    have h0 : (∑ s ∈ Finset.range (runLen (p :: LG) 0), f (start (p :: LG) 0 + s)) =
        ∑ s ∈ Finset.range (p.2 + 1), f s := by
      simp [runLen, start, Nat.add_comm]
    have hY0 : y (start (p :: LG) 0) = y 0 := rfl
    rw [h₁, h₂, base_cons, KR_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    beta_reduce
    rw [hF, hY, h0, hY0]

theorem base_length (LG : List (List (Gate V) × ℕ)) : (base LG).length = LG.length := by
  simp [base]

theorem start_zero (LG : List (List (Gate V) × ℕ)) : start LG 0 = 0 := by
  cases LG <;> rfl

theorem start_length (LG : List (List (Gate V) × ℕ)) : start LG LG.length = (expand LG).length := by
  induction LG with
  | nil => rfl
  | cons p LG ih =>
    simp only [List.length_cons, start, ih, expand_cons, List.length_append, List.length_replicate]
    ring

theorem start_succ (LG : List (List (Gate V) × ℕ)) (t : ℕ) (ht : t < LG.length) :
    start LG t + runLen LG t = start LG (t + 1) := by
  induction LG generalizing t with
  | nil => simp at ht
  | cons p LG ih =>
    cases t with
    | zero => simp [start, runLen, start_zero]; try ring
    | succ t =>
      simp only [List.length_cons] at ht
      have := ih t (by omega)
      simp only [start, runLen, List.getD_cons_succ] at this ⊢
      omega

theorem start_mono (LG : List (List (Gate V) × ℕ)) (t t' : ℕ) (htt : t ≤ t') (ht' : t' ≤ LG.length) :
    start LG t ≤ start LG t' := by
  induction t' with
  | zero => have : t = 0 := by omega
            subst this; exact le_rfl
  | succ t' ih =>
    rcases Nat.eq_or_lt_of_le htt with h | h
    · subst h; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := start_succ LG t' (by omega)
      omega

theorem expand_getD_start (LG : List (List (Gate V) × ℕ)) (t : ℕ) (ht : t < LG.length) :
    (expand LG).getD (start LG t) [] = (base LG).getD t [] := by
  induction LG generalizing t with
  | nil => simp at ht
  | cons p LG ih =>
    cases t with
    | zero => simp [expand, base, start]
    | succ t =>
      simp only [List.length_cons] at ht
      rw [expand_cons, base_cons, List.getD_cons_succ]
      have e : start (p :: LG) (t + 1) = (p.1 :: List.replicate p.2 (idleLayer V)).length + start LG t := by
        simp [start]; ring
      rw [e, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ih t (by omega)]

theorem expand_getD_idle (LG : List (List (Gate V) × ℕ)) (t i : ℕ) (ht : t < LG.length)
    (hi0 : 0 < i) (hi : i < runLen LG t) :
    (expand LG).getD (start LG t + i) [] = idleLayer V := by
  induction LG generalizing t with
  | nil => simp at ht
  | cons p LG ih =>
    cases t with
    | zero =>
      simp only [runLen, List.getD_cons_zero] at hi
      simp only [start, Nat.zero_add, expand_cons]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    | succ t =>
      simp only [List.length_cons] at ht
      simp only [runLen, List.getD_cons_succ] at hi
      rw [expand_cons]
      have e : start (p :: LG) (t + 1) + i =
          (p.1 :: List.replicate p.2 (idleLayer V)).length + (start LG t + i) := by
        simp [start]; ring
      rw [e, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact ih t (by omega) (by simpa [runLen] using hi)

theorem exists_run (LG : List (List (Gate V) × ℕ)) (s : ℕ) (hs : s < (expand LG).length) :
    ∃ t < LG.length, start LG t ≤ s ∧ s < start LG t + runLen LG t := by
  induction LG generalizing s with
  | nil => simp [expand] at hs
  | cons p LG ih =>
    rw [expand_cons, List.length_append] at hs
    simp only [List.length_cons, List.length_replicate] at hs
    by_cases h : s < p.2 + 1
    · refine ⟨0, by simp, by simp [start], by simp [start, runLen]; omega⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih (s - (p.2 + 1)) (by omega)
      refine ⟨t + 1, by simp; omega, ?_, ?_⟩
      · simp only [start]; omega
      · simp only [start, runLen, List.getD_cons_succ] at h2 ⊢; omega

/-! ## From inflation moves to gap lists -/

noncomputable def mkLG (m : ℕ) (blocks : List (List (List (Gate V)))) : List (List (Gate V) × ℕ) :=
  blocks.flatMap fun b => (b.dropLast.map fun L => (L, 0)) ++ [(b.getLast?.getD [], m)]

theorem block_eq (b : List (List (Gate V))) (hb : b ≠ []) :
    b.dropLast ++ [b.getLast?.getD []] = b := by
  rw [List.getLast?_eq_getLast hb, Option.getD_some]
  exact List.dropLast_append_getLast hb

theorem expand_append (A B : List (List (Gate V) × ℕ)) : expand (A ++ B) = expand A ++ expand B := by
  simp [expand, List.flatMap_append]

theorem base_append (A B : List (List (Gate V) × ℕ)) : base (A ++ B) = base A ++ base B := by
  simp [base]

theorem expand_zeros (l : List (List (Gate V))) : expand (l.map fun L => (L, 0)) = l := by
  induction l with
  | nil => rfl
  | cons L l ih =>
    rw [List.map_cons, expand_cons]
    simp [ih]

theorem base_mkLG (m : ℕ) (blocks : List (List (List (Gate V)))) (hne : ∀ b ∈ blocks, b ≠ []) :
    base (mkLG m blocks) = blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb := hne b (List.mem_cons_self ..)
    have hbs : ∀ b ∈ bs, b ≠ [] := fun b' h => hne b' (List.mem_cons_of_mem _ h)
    simp only [mkLG, List.flatMap_cons] at ih ⊢
    rw [base_append, ih hbs, base_append, List.flatten_cons]
    congr 1
    simp only [base, List.map_map, List.map_cons, List.map_nil]
    have : (Prod.fst ∘ fun L : List (Gate V) => (L, (0 : ℕ))) = id := rfl
    rw [this, List.map_id]
    exact block_eq b hb

theorem expand_mkLG (m : ℕ) (blocks : List (List (List (Gate V)))) (hne : ∀ b ∈ blocks, b ≠ []) :
    expand (mkLG m blocks) = (blocks.map fun b => b ++ List.replicate m (idleLayer V)).flatten := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb := hne b (List.mem_cons_self ..)
    have hbs : ∀ b ∈ bs, b ≠ [] := fun b' h => hne b' (List.mem_cons_of_mem _ h)
    simp only [mkLG, List.flatMap_cons, List.map_cons, List.flatten_cons] at ih ⊢
    rw [expand_append, ih hbs, expand_append, expand_zeros]
    congr 1
    rw [show expand [(b.getLast?.getD [], m)] = b.getLast?.getD [] :: List.replicate m (idleLayer V) by
      simp [expand]]
    conv_rhs => rw [← block_eq b hb]
    simp

theorem gap_mkLG (m : ℕ) (blocks : List (List (List (Gate V)))) (q : List (Gate V) × ℕ)
    (hq : q ∈ mkLG m blocks) : q.2 ≤ m := by
  simp only [mkLG, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hq
  obtain ⟨b, _, h⟩ := hq
  rcases h with ⟨L, _, rfl⟩ | rfl
  · simp
  · simp

theorem runLen_le (m : ℕ) (LG : List (List (Gate V) × ℕ)) (hg : ∀ q ∈ LG, q.2 ≤ m) (t : ℕ) :
    runLen LG t ≤ m + 1 := by
  unfold runLen
  by_cases ht : t < LG.length
  · rw [List.getD_eq_getElem _ _ ht]
    have := hg _ (List.getElem_mem ht)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem idle_filterMap : (idleLayer V).filterMap Gate.measLabel? = [] := by
  unfold idleLayer
  rw [List.filterMap_map]
  apply List.filterMap_eq_nil_iff.mpr
  intro a _; rfl

theorem measLabels_expand (LG : List (List (Gate V) × ℕ)) :
    (expand LG).flatten.filterMap Gate.measLabel? = (base LG).flatten.filterMap Gate.measLabel? := by
  induction LG with
  | nil => rfl
  | cons p LG ih =>
    rw [expand_cons, base_cons, List.flatten_append, List.flatten_cons, List.flatten_cons,
      List.filterMap_append, List.filterMap_append, List.filterMap_append, ih]
    congr 1
    have : (List.replicate p.2 (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
      induction p.2 with
      | zero => rfl
      | succ k ihk =>
        rw [List.replicate_succ, List.flatten_cons, List.filterMap_append, idle_filterMap, ihk]
        rfl
    rw [this, List.append_nil]

theorem prep_not_idle (v : V) : Gate.prep v ∉ idleLayer V := by
  unfold idleLayer
  simp

/-! ## Circuit-level Kraus relation -/

def extF {D : ℕ} (F : Fault D V) : ℕ → V → Pauli :=
  fun s => if h : s < D then F ⟨s, h⟩ else fun _ => Pauli.I

def extY {D : ℕ} (y : Fin D → V → Fin 2) : ℕ → V → Fin 2 :=
  fun s => if h : s < D then y ⟨s, h⟩ else fun _ => 0

theorem KR_congr (Ls : List (List (Gate V))) (f f₂ : ℕ → V → Pauli) (y y₂ : ℕ → V → Fin 2)
    (x : Record) (hf : ∀ s < Ls.length, f s = f₂ s) (hy : ∀ s < Ls.length, y s = y₂ s) :
    KR Ls f y x = KR Ls f₂ y₂ x := by
  unfold KR
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [hf s hs, hy s hs]

theorem noisyKraus_eq (C : Circuit V) (F : Fault C.depth V) (x : Record) (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F x y = KR C.layers (extF F) (extY y) x := by
  unfold Circuit.noisyKraus KR
  congr 2
  apply List.ext_getElem
  · simp [Circuit.depth]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi : i < C.depth := by simpa using h1
    simp only [extF, extY, dif_pos hi, Circuit.layerAt]
    rfl

theorem conj_sign {c : ℂ} (hc : IsSign c) (K ρ : Op V) : conj (c • K) ρ = conj K ρ := by
  unfold conj
  rcases hc with rfl | rfl <;> simp [Matrix.conjTranspose_smul]

section circ

variable (LG : List (List (Gate V) × ℕ)) (C C' : Circuit V)
  (hC : C.layers = base LG) (hC' : C'.layers = expand LG)

include hC in
theorem depth_eq : C.depth = LG.length := by
  rw [Circuit.depth, hC, base_length]

include hC' in
theorem depth'_eq : C'.depth = (expand LG).length := by
  rw [Circuit.depth, hC']

include hC hC' in
theorem start_lt (t : ℕ) (ht : t < C.depth) : start LG t < C'.depth := by
  rw [depth_eq LG C hC] at ht
  rw [depth'_eq LG C' hC', ← start_length]
  have h1 := start_succ LG t ht
  have h2 := start_mono LG (t + 1) LG.length (by omega) le_rfl
  have : 0 < runLen LG t := by simp [runLen]
  omega

/-- the fault on `C` obtained by collecting each run of `C'` -/
def Fcontr {D' : ℕ} (F' : Fault D' V) : Fault C.depth V :=
  fun t v => (∑ s ∈ Finset.range (runLen LG t.val), extF F' (start LG t.val + s)) v

include hC hC' in
theorem kraus_rel (F' : Fault C'.depth V) (X : Record) (y' : Fin C'.depth → V → Fin 2) :
    ∃ c, IsSign c ∧ C'.noisyKraus F' X y' =
      c • C.noisyKraus (Fcontr LG C F') X
        (fun t => y' ⟨start LG t.val, start_lt LG C C' hC hC' t.val t.isLt⟩) := by
  obtain ⟨c, hc, h⟩ := KR_inflate LG (extF F') (extY y') X
  refine ⟨c, hc, ?_⟩
  rw [noisyKraus_eq C' F' X y', noisyKraus_eq C _ X _]
  have e1 : KR C'.layers (extF F') (extY y') X = KR (expand LG) (extF F') (extY y') X := by
    rw [hC']
  rw [e1, h]
  apply congrArg (c • ·)
  have e2 : KR (base LG) (fun t => ∑ s ∈ Finset.range (runLen LG t), extF F' (start LG t + s))
      (fun t => extY y' (start LG t)) X =
      KR C.layers (fun t => ∑ s ∈ Finset.range (runLen LG t), extF F' (start LG t + s))
      (fun t => extY y' (start LG t)) X := by
    rw [hC]
  rw [e2]
  apply KR_congr
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show extF (Fcontr LG C F') s = Fcontr LG C F' ⟨s, hs'⟩ from dif_pos hs']
    rfl
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show extY (fun t : Fin C.depth => y' ⟨start LG t.val, start_lt LG C C' hC hC' t.val t.isLt⟩) s
      = y' ⟨start LG s, start_lt LG C C' hC hC' s hs'⟩ from dif_pos hs']
    exact dif_pos (start_lt LG C C' hC hC' s hs')

theorem start_strict (t t' : ℕ) (htt : t < t') (ht' : t' ≤ LG.length) :
    start LG t < start LG t' := by
  have h1 := start_succ LG t (by omega)
  have h2 := start_mono LG (t + 1) t' (by omega) ht'
  have : 0 < runLen LG t := by simp [runLen]
  omega

theorem start_inj (t t' : ℕ) (ht : t < LG.length) (ht' : t' < LG.length)
    (h : start LG t = start LG t') : t = t' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := start_strict LG t t' hlt ht'.le; omega
  · have := start_strict LG t' t hlt ht.le; omega

include hC hC' in
theorem layerAt_start (t : ℕ) (ht : t < C.depth) : C'.layerAt (start LG t) = C.layerAt t := by
  unfold Circuit.layerAt
  rw [hC', hC, expand_getD_start LG t (by rwa [depth_eq LG C hC] at ht)]

include hC hC' in
theorem not_prep_idle (s : ℕ) (hs : s < C'.depth) (hns : ∀ t < C.depth, start LG t ≠ s) (v : V) :
    ¬ C'.IsPrepAt s v := by
  rw [depth'_eq LG C' hC'] at hs
  obtain ⟨t, ht, h1, h2⟩ := exists_run LG s hs
  have ht' : t < C.depth := by rwa [depth_eq LG C hC]
  have hne := hns t ht'
  obtain ⟨i, rfl⟩ : ∃ i, s = start LG t + i := ⟨s - start LG t, by omega⟩
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (by simp) hne
    · exact h
  unfold Circuit.IsPrepAt Circuit.layerAt
  rw [hC', expand_getD_idle LG t i ht hi0 (by omega)]
  exact prep_not_idle v

open Classical in
include hC hC' in
theorem branch_eq (F' : Fault C'.depth V) (X : Record) (ρ : Op V) :
    (∑ y' : Fin C'.depth → V → Fin 2,
      if (∀ s v, y' s v ≠ 0 → C'.IsPrepAt s v) then conj (C'.noisyKraus F' X y') ρ else 0) =
    ∑ y : Fin C.depth → V → Fin 2,
      if (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) then conj (C.noisyKraus (Fcontr LG C F') X y) ρ
      else 0 := by
  have hlt := start_lt LG C C' hC hC'
  let yR : (Fin C'.depth → V → Fin 2) → (Fin C.depth → V → Fin 2) :=
    fun y' t => y' ⟨start LG t.val, hlt t.val t.isLt⟩
  have step1 : ∀ y' : Fin C'.depth → V → Fin 2,
      (if (∀ s v, y' s v ≠ 0 → C'.IsPrepAt s v) then conj (C'.noisyKraus F' X y') ρ else 0) =
      (if (∀ s v, y' s v ≠ 0 → C'.IsPrepAt s v) then
        conj (C.noisyKraus (Fcontr LG C F') X (yR y')) ρ else 0) := by
    intro y'
    obtain ⟨c, hc, h⟩ := kraus_rel LG C C' hC hC' F' X y'
    rw [h, conj_sign hc]
  rw [Finset.sum_congr rfl fun y' _ => step1 y']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let yE : (Fin C.depth → V → Fin 2) → (Fin C'.depth → V → Fin 2) := fun y s =>
    if h : ∃ t : Fin C.depth, start LG t.val = s.val then y h.choose else fun _ => 0
  have hD := depth_eq LG C hC
  have yR_yE : ∀ y, yR (yE y) = y := by
    intro y
    funext t v
    have hex : ∃ t' : Fin C.depth, start LG t'.val = start LG t.val := ⟨t, rfl⟩
    simp only [yR, yE, dif_pos hex]
    have : hex.choose = t := by
      apply Fin.ext
      exact start_inj LG _ _ (by rw [← hD]; exact hex.choose.isLt) (by rw [← hD]; exact t.isLt)
        hex.choose_spec
    rw [this]
  apply Finset.sum_bij' (fun y' _ => yR y') (fun y _ => yE y)
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    intro t v hne
    have := hy' ⟨start LG t.val, hlt t.val t.isLt⟩ v hne
    unfold Circuit.IsPrepAt at this ⊢
    rwa [layerAt_start LG C C' hC hC' t.val t.isLt] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro s v hne
    simp only [yE] at hne
    split_ifs at hne with hex
    · have := hy hex.choose v hne
      unfold Circuit.IsPrepAt at this ⊢
      rw [← hex.choose_spec, layerAt_start LG C C' hC hC' _ hex.choose.isLt]
      exact this
    · exact absurd rfl hne
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    funext s v
    simp only [yE, yR]
    split_ifs with hex
    · congr 1
      exact Fin.ext hex.choose_spec
    · by_contra hne
      have := hy' s v (Ne.symm hne)
      exact not_prep_idle LG C C' hC hC' s.val s.isLt
        (fun t ht h => hex ⟨⟨t, ht⟩, h⟩) v this
  · intro y _
    exact yR_yE y
  · intro y' _
    rfl

include hC hC' in
theorem measLabels_eq : C'.measLabels = C.measLabels := by
  unfold Circuit.measLabels Circuit.measLabelList
  rw [hC', hC, measLabels_expand]

theorem restrict_refl (Φ : Op V → Op V) (ρ : Op V) :
    restrictChannel (Function.Embedding.refl V) Φ ρ = Φ ρ := by
  unfold restrictChannel
  have h1 : embedState (Function.Embedding.refl V) ρ = ρ := by
    ext i j
    unfold embedState
    rw [Matrix.of_apply, if_pos]
    · rfl
    · intro v hv
      exact absurd rfl (hv v)
  rw [h1]
  ext a b
  unfold ptraceTo
  rw [Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [if_pos]
      refine ⟨rfl, rfl, fun v hv => absurd rfl (hv v)⟩
    · intro j _ hj
      rw [if_neg]
      intro h; exact hj h.2.1
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h; exact hi h.1
  · intro h; exact absurd (Finset.mem_univ a) h

include hC hC' in
theorem channel_eq (F' : Fault C'.depth V) :
    C.noisyChannel (Fcontr LG C F') =
      restrictChannel (Function.Embedding.refl V) (C'.noisyChannel F') := by
  funext ρ
  rw [restrict_refl]
  have hlab := measLabels_eq LG C C' hC hC'
  let e : (C'.measLabels → Fin 2) ≃ (C.measLabels → Fin 2) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight (fun l => by rw [hlab])) (Equiv.refl _)
  have hext : ∀ x', C'.extLabels x' = C.extLabels (e x') := by
    intro x'
    funext l
    unfold Circuit.extLabels
    by_cases h : l ∈ C.measLabels
    · have h' : l ∈ C'.measLabels := by rw [hlab]; exact h
      rw [dif_pos h', dif_pos h]
      rfl
    · have h' : l ∉ C'.measLabels := by rw [hlab]; exact h
      rw [dif_neg h', dif_neg h]
  unfold Circuit.noisyChannel Circuit.noisyBranch
  symm
  rw [Finset.sum_congr rfl fun x' _ => branch_eq LG C C' hC hC' F' (C'.extLabels x') ρ]
  simp only [hext]
  exact Fintype.sum_equiv e _ _ (fun x' => rfl)

theorem run_disjoint (t₁ t₂ i₁ i₂ : ℕ) (h₁ : t₁ < LG.length) (h₂ : t₂ < LG.length)
    (hi₁ : i₁ < runLen LG t₁) (hi₂ : i₂ < runLen LG t₂) (h : start LG t₁ + i₁ = start LG t₂ + i₂) :
    t₁ = t₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have a := start_succ LG t₁ h₁
    have b := start_mono LG (t₁ + 1) t₂ (by omega) h₂.le
    omega
  · have a := start_succ LG t₂ h₂
    have b := start_mono LG (t₂ + 1) t₁ (by omega) h₁.le
    omega

include hC hC' in
theorem run_lt (t i : ℕ) (ht : t < C.depth) (hi : i < runLen LG t) : start LG t + i < C'.depth := by
  rw [depth_eq LG C hC] at ht
  rw [depth'_eq LG C' hC', ← start_length]
  have a := start_succ LG t ht
  have b := start_mono LG (t + 1) LG.length (by omega) le_rfl
  omega

include hC hC' in
theorem supp_contr (F'' : Fault C'.depth V) (w : Fin C.depth × V)
    (hw : w ∈ (Fcontr LG C F'').supp) :
    ∃ i < runLen LG w.1.val, ∃ h : start LG w.1.val + i < C'.depth,
      ((⟨start LG w.1.val + i, h⟩ : Fin C'.depth), w.2) ∈ F''.supp := by
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  have hw' : (∑ s ∈ Finset.range (runLen LG w.1.val), extF F'' (start LG w.1.val + s)) w.2 ≠
      Pauli.I := hw
  rw [Finset.sum_apply] at hw'
  by_contra hcon
  push_neg at hcon
  apply hw'
  show _ = (0 : Pauli)
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  have hlt := run_lt LG C C' hC hC' w.1.val i w.1.isLt hi
  simp only [extF, dif_pos hlt]
  exact hcon i hi hlt

include hC hC' in
theorem ls_contr (m : ℕ) (hg : ∀ q ∈ LG, q.2 ≤ m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F' : Ω → Fault C'.depth V)
    (hF : IsLocalStochastic μ F' p) :
    IsLocalStochastic μ (fun ω => Fcontr LG C (F' ω)) (((m : ℝ) + 1) * p) := by
  refine ⟨by exact (measurable_of_countable (Fcontr LG C (D' := C'.depth))).comp hF.1, fun W => ?_⟩
  show μ {ω | W ⊆ (Fcontr LG C (F' ω)).supp} ≤ _
  have hD := depth_eq LG C hC
  set Cs := W.pi (fun w => Finset.range (runLen LG w.1.val)) with hCs
  let T : ((w : Fin C.depth × V) → w ∈ W → ℕ) → Finset (Fin C'.depth × V) := fun c =>
    Finset.univ.filter (fun u => ∃ w, ∃ hw : w ∈ W, u.1.val = start LG w.1.val + c w hw ∧ u.2 = w.2)
  have hTcard : ∀ c ∈ Cs, W.card ≤ (T c).card := by
    intro c hc
    have hc' : ∀ w (hw : w ∈ W), c w hw < runLen LG w.1.val := fun w hw =>
      Finset.mem_range.mp (Finset.mem_pi.mp hc w hw)
    rw [← Finset.card_attach (s := W)]
    apply Finset.card_le_card_of_injOn
      (fun ww : {w // w ∈ W} => ((⟨start LG ww.1.1.val + c ww.1 ww.2,
        run_lt LG C C' hC hC' _ _ ww.1.1.isLt (hc' ww.1 ww.2)⟩ : Fin C'.depth), ww.1.2))
    · intro ww _
      simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨ww.1, ww.2, rfl, rfl⟩
    · intro ww₁ _ ww₂ _ h12
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h12
      have ht : ww₁.1.1.val = ww₂.1.1.val :=
        run_disjoint LG _ _ _ _ (by rw [← hD]; exact ww₁.1.1.isLt) (by rw [← hD]; exact ww₂.1.1.isLt)
          (hc' ww₁.1 ww₁.2) (hc' ww₂.1 ww₂.2) h12.1
      apply Subtype.ext
      exact Prod.ext (Fin.ext ht) h12.2
  have hEsub : {ω | W ⊆ (Fcontr LG C (F' ω)).supp} ⊆ ⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp} := by
    intro ω hω
    have hch : ∀ w (hw : w ∈ W), ∃ i < runLen LG w.1.val, ∃ h : start LG w.1.val + i < C'.depth,
        ((⟨start LG w.1.val + i, h⟩ : Fin C'.depth), w.2) ∈ (F' ω).supp :=
      fun w hw => supp_contr LG C C' hC hC' (F' ω) w (hω hw)
    choose c hcr hcl hcs using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr fun w hw => Finset.mem_range.mpr (hcr w hw), ?_⟩
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, h1, h2⟩ := hu
    have : u = ((⟨start LG w.1.val + c w hw, hcl w hw⟩ : Fin C'.depth), w.2) :=
      Prod.ext (Fin.ext h1) h2
    rw [this]; exact hcs w hw
  have hterm : ∀ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ W.card) := by
    intro c hc
    calc μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ (T c).card) := hF.2 (T c)
      _ ≤ ENNReal.ofReal (p ^ W.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hp0 hp1 (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ ((m : ℝ) + 1) ^ W.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ w ∈ W, ((Finset.range (runLen LG w.1.val)).card : ℝ)) ≤ ∏ _w ∈ W, ((m : ℝ) + 1) := by
          apply Finset.prod_le_prod (fun w _ => by positivity)
          intro w _
          rw [Finset.card_range]
          have := runLen_le m LG hg w.1.val
          exact_mod_cast this
      _ = ((m : ℝ) + 1) ^ W.card := by rw [Finset.prod_const]
  calc μ {ω | W ⊆ (Fcontr LG C (F' ω)).supp} ≤ μ (⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp}) :=
        measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (p ^ W.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * p ^ W.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((((m : ℝ) + 1) * p) ^ W.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)

end circ

end Infl

open Infl in
/-- Lemma 5.2.4 (arXiv:2604.05870v1, p. 48), circuit inflation. -/
theorem solution (m : ℕ) :
    ∃ Λ lam : ℝ, 0 < Λ ∧ 0 < lam ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (C C' : Circuit V), C.WellFormed →
        IsInflationMove m C C' → Gtrsim Λ lam C' C := by
  refine ⟨(m : ℝ) + 1, 1, by positivity, one_pos, ?_⟩
  intro V _ _ C C' _ hI
  obtain ⟨blocks, hne, hC, hC'⟩ := hI
  have hb : C.layers = base (mkLG m blocks) := by rw [hC, base_mkLG m blocks hne]
  have he : C'.layers = expand (mkLG m blocks) := by rw [hC', expand_mkLG m blocks hne]
  refine ⟨by positivity, one_pos, ?_⟩
  intro Ω _ μ _ p hp0 hp1 F' hF'
  refine ⟨fun ω => Fcontr (mkLG m blocks) C (F' ω), ?_,
    fun ω => channel_eq (mkLG m blocks) C C' hb he (F' ω)⟩
  rw [Real.rpow_one]
  exact ls_contr (mkLG m blocks) C C' hb he m (gap_mkLG m blocks) μ p hp0 hp1 F' hF'
