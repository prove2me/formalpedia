-- Prove2me | solution 1 for TightPQRepetition.Main.PreImpl.preprocessor_efficient
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:56:32.255091+00:00
-- url     : https://prove2.me/submissions/74992e5f-be8c-4944-8fa1-73b9ec2c113a

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.and {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x && b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 && x 1]) 3 :=
    ⟨[.input 0, .input 1, .and 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem computedBySize_mono {f : Bits → Bits} {n s t : ℕ} (h : ComputedBySize f n s)
    (hst : s ≤ t) : ComputedBySize f n t := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hst, h2.trans hst, h3⟩

theorem computedBySize_of_net {f : Bits → Bits} {n L t : ℕ} {F : (ℕ → Bool) → List Bool}
    (hF : Net F t)
    (h : ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ L ∧
      ∀ i < L, (packOne (f x)).getD i false = (F (inp x)).getD i false) :
    ComputedBySize f n (L * (t + 2) + L) := by
  have key : ∀ i : Fin L, ∃ C : MIPRE.SAT.Circuit, C.size ≤ t + 2 ∧
      ∀ y, C.eval y = (F y).getD i false := by
    intro i
    obtain ⟨gs, ps, h1, h2, h3⟩ := Net.get hF i
    have hlen := congrArg List.length (h3 (fun _ => false))
    simp only [List.length_singleton, List.length_map] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
    have hp : p < gs.length := h2 p (by simp)
    refine ⟨⟨n, gs ++ [.or p p]⟩, by simp [MIPRE.SAT.Circuit.size]; omega, fun y => ?_⟩
    have hlt : gs.length < (gs ++ [Gate.or p p]).length := by simp
    have hy := h3 y
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    have hne : gs ++ [Gate.or p p] ≠ [] := by simp
    simp only [MIPRE.SAT.Circuit.eval, if_neg hne]
    have e : (gs ++ [Gate.or p p]).length - 1 = gs.length := by simp
    rw [e, ← getD_vals_eq_valueAt (⟨n, gs ++ [Gate.or p p]⟩ : MIPRE.SAT.Circuit) y gs.length hlt]
    show (vals y (gs ++ [Gate.or p p])).getD gs.length false = _
    rw [vals_snoc, List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals]
    simp only [Nat.sub_self, List.getD_cons_zero, Gate.eval, Bool.or_self]
    exact hy.symm
  choose C hC hCe using key
  refine ⟨L, C, by omega, ?_, fun x hx => ⟨(h x hx).1, fun i => ?_⟩⟩
  · calc ∑ i, (C i).size ≤ ∑ _i : Fin L, (t + 2) := Finset.sum_le_sum fun i _ => hC i
      _ = L * (t + 2) := by simp
      _ ≤ _ := by omega
  · rw [(h x hx).2 i i.2]
    exact (hCe i (inp x)).symm

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_eval (P : Polynomial ℕ) : PolyBound (fun n => P.eval n) := ⟨P, fun _ => le_rfl⟩

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

/-! ## Circuit actions -/

/-! ## Netlist simulation -/

/-! ## Copying classical values into wires -/

/-! ## Running a circuit on a sub-register -/

/-! ## Precomposition of a distinguisher -/

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! A calculus of polynomial-size circuit families on bounded strings. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.Rev
  MIPRE.SAT

/-- A set of input assignments reading only the first `n` input bits. -/
structure Dom where
  α : Type
  w : α → ℕ → Bool
  n : ℕ
  hw : ∀ a m, n ≤ m → w a m = false

/-- A Boolean function computed by a netlist of size `s`. -/
def Bl (D : Dom) (b : D.α → Bool) (s : ℕ) : Prop :=
  ∃ F : (ℕ → Bool) → List Bool, Net F s ∧ ∀ a, F (D.w a) = [b a]

lemma Bl.mono {D : Dom} {b : D.α → Bool} {s t : ℕ} (h : Bl D b s) (hst : s ≤ t) : Bl D b t := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.mono hst, h2⟩

lemma Bl.congr {D : Dom} {b c : D.α → Bool} {s : ℕ} (h : Bl D b s) (e : ∀ a, c a = b a) :
    Bl D c s := by
  have : c = b := funext e
  rw [this]; exact h

lemma Bl.const (D : Dom) (v : Bool) : Bl D (fun _ => v) 1 :=
  ⟨fun _ => [v], Net.const v, fun _ => rfl⟩

lemma Bl.input (D : Dom) (i : ℕ) : Bl D (fun a => D.w a i) 1 :=
  ⟨fun x => [x i], Net.input i, fun _ => rfl⟩

lemma Bl.not {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) : Bl D (fun a => !(b a)) (s + 3) := by
  obtain ⟨F, h1, h2⟩ := h
  have h3 : Net (fun x => [(F x).getD 0 false]) (s + 1) := Net.get h1 0
  exact ⟨_, Net.not (a := fun x => (F x).getD 0 false) h3, fun a => by simp [h2 a]⟩

lemma Bl.and {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a && c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.and (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.or {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a || c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.or (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.any {D : Dom} {γ : Type} (l : List γ) (b : γ → D.α → Bool) (s : ℕ)
    (h : ∀ c ∈ l, Bl D (b c) s) : Bl D (fun a => l.any (fun c => b c a)) (l.length * (s + 6) + 1) := by
  induction l with
  | nil => exact Bl.mono (Bl.const D false) (by omega)
  | cons c l ih =>
    have := Bl.or (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
    refine (this.congr fun a => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

/-- The joint netlist of finitely many Boolean functions. -/
lemma net_joint {D : Dom} (M : ℕ) (b : ℕ → D.α → Bool) (s : ℕ) (h : ∀ p < M, Bl D (b p) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (M * s) ∧
      ∀ a, F (D.w a) = List.ofFn (fun p : Fin M => b p a) := by
  choose F hF1 hF2 using fun p : Fin M => h p p.2
  have : ∀ p : Fin M, Net (fun x => [(F p x).getD 0 false]) (s + 1) := fun p => Net.get (hF1 p) 0
  have := Net.flatMap (List.finRange M) (fun p x => F p x) s (fun p _ => hF1 p)
  rw [List.length_finRange] at this
  refine ⟨_, this, fun a => ?_⟩
  simp [hF2, List.ofFn_eq_map, List.map_eq_flatMap]

/-! ## Polynomial bounds in a size parameter -/

def PB {I : Type} (z : I → ℕ) (g : I → ℕ) : Prop := ∃ c d : ℕ, ∀ i, g i ≤ c * (z i + 1) ^ d

lemma PB.le {I : Type} {z g h : I → ℕ} (hh : PB z h) (e : ∀ i, g i ≤ h i) : PB z g := by
  obtain ⟨c, d, k⟩ := hh
  exact ⟨c, d, fun i => (e i).trans (k i)⟩

lemma PB.const {I : Type} (z : I → ℕ) (n : ℕ) : PB z (fun _ => n) := ⟨n, 0, fun i => by simp⟩

lemma PB.self {I : Type} (z : I → ℕ) : PB z z := ⟨1, 1, fun i => by simp⟩

lemma PB.add {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i + h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c + c', d + d', fun i => ?_⟩
  have h1 : (z i + 1) ^ d ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (z i + 1) ^ d' ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact add_le_add ((k i).trans (Nat.mul_le_mul_left _ h1)) ((k' i).trans (Nat.mul_le_mul_left _ h2))

lemma PB.mul {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i * h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c * c', d + d', fun i => ?_⟩
  calc g i * h i ≤ (c * (z i + 1) ^ d) * (c' * (z i + 1) ^ d') := Nat.mul_le_mul (k i) (k' i)
    _ = c * c' * (z i + 1) ^ (d + d') := by rw [pow_add]; ring

lemma PB.pow {I : Type} {z g : I → ℕ} (a : PB z g) (n : ℕ) : PB z (fun i => g i ^ n) := by
  induction n with
  | zero => simpa using PB.const z 1
  | succ n ih => simpa [pow_succ] using PB.mul ih a

lemma PB.comp {I J : Type} {z g : I → ℕ} (a : PB z g) (f : J → I) :
    PB (fun j => z (f j)) (fun j => g (f j)) := by
  obtain ⟨c, d, k⟩ := a
  exact ⟨c, d, fun j => k (f j)⟩

/-- A polynomially bounded function applied to a polynomially bounded argument. -/
lemma PB.polyBound {I : Type} {z g : I → ℕ} {s : ℕ → ℕ} (hs : PolyBound s) (a : PB z g)
    {h : I → ℕ} (e : ∀ i, h i ≤ s (g i)) : PB z h := by
  obtain ⟨P, hP⟩ := hs
  have key : PB z (fun i => P.eval (g i)) := by
    clear hP e
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa using PB.add hp hq
    | monomial n c => simpa [Polynomial.eval_monomial] using PB.mul (PB.const z c) (PB.pow a n)
  exact PB.le key fun i => (e i).trans (hP _)

/-! ## Polynomial families of Boolean functions and strings -/

variable {I J : Type} {D : I → Dom} {z : I → ℕ}

def PBl (D : I → Dom) (z : I → ℕ) (b : ∀ i, (D i).α → Bool) : Prop :=
  ∃ s : I → ℕ, PB z s ∧ ∀ i, Bl (D i) (b i) (s i)

def PS (D : I → Dom) (z : I → ℕ) (f : ∀ i, (D i).α → Bits) : Prop :=
  ∃ M s : I → ℕ, PB z M ∧ PB z s ∧ ∀ i, (∀ a, (f i a).length ≤ M i) ∧
    ∀ p, Bl (D i) (fun a => decide (p < (f i a).length)) (s i) ∧
      Bl (D i) (fun a => (f i a).getD p false) (s i)

lemma PBl.congr {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (e : ∀ i a, c i a = b i a) :
    PBl D z c := by
  have : c = b := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.congr {f g : ∀ i, (D i).α → Bits} (h : PS D z f) (e : ∀ i a, g i a = f i a) :
    PS D z g := by
  have : g = f := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.reindex {f : ∀ i, (D i).α → Bits} (h : PS D z f) (g : J → I) :
    PS (fun j => D (g j)) (fun j => z (g j)) (fun j => f (g j)) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M (g j), fun j => s (g j), PB.comp hM g, PB.comp hs g, fun j => k (g j)⟩

lemma PBl.const (v : I → Bool) : PBl D z (fun i _ => v i) :=
  ⟨fun _ => 1, PB.const z 1, fun i => Bl.const (D i) (v i)⟩

lemma PBl.not {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PBl D z (fun i a => !(b i a)) := by
  obtain ⟨s, hs, k⟩ := h
  exact ⟨_, PB.add hs (PB.const z 3), fun i => Bl.not (k i)⟩

lemma PBl.and {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a && c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.and (k i) (l i)⟩

lemma PBl.or {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a || c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.or (k i) (l i)⟩

lemma PBl.ite {b c d : ∀ i, (D i).α → Bool} (h : PBl D z b) (h1 : PBl D z c) (h2 : PBl D z d) :
    PBl D z (fun i a => if b i a then c i a else d i a) :=
  PBl.congr (PBl.or (PBl.and h h1) (PBl.and (PBl.not h) h2)) fun i a => by
    cases b i a <;> simp

lemma PBl.any {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).any (fun l => b i l a)) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  have : PB z (fun i => c * (z i + 1) ^ d) :=
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  refine ⟨fun i => T i * (c * (z i + 1) ^ d + 6) + 1,
    PB.add (PB.mul hT (PB.add this (PB.const z 6))) (PB.const z 1), fun i => ?_⟩
  have := Bl.any (D := D i) (List.range (T i)) (b i) (c * (z i + 1) ^ d) (fun l hl => by
    have hl' := List.mem_range.1 hl
    exact (k ⟨i, ⟨l, hl'⟩⟩).mono (hs ⟨i, ⟨l, hl'⟩⟩))
  simpa using this

lemma PBl.all {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).all (fun l => b i l a)) :=
  PBl.congr (PBl.not (PBl.any (b := fun i l a => !(b i l a)) hT (PBl.not h))) fun i a => by
    rw [List.any_eq_not_all_not]; simp

lemma PS.has {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => decide (p i < (f i a).length)) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).1⟩

lemma PS.bit {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => (f i a).getD (p i) false) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).2⟩

lemma PS.width {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    ∃ M : I → ℕ, PB z M ∧ ∀ i a, (f i a).length ≤ M i := by
  obtain ⟨M, _, hM, _, k⟩ := h
  exact ⟨M, hM, fun i => (k i).1⟩

/-- Build a string from its presence and data bits. -/
lemma PS.mk {f : ∀ i, (D i).α → Bits} {M : I → ℕ} (hM : PB z M) (hlen : ∀ i a, (f i a).length ≤ M i)
    (h1 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (f j.1 a).length)))
    (h2 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => (f j.1 a).getD j.2 false)) : PS D z f := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h1
  obtain ⟨t, ⟨c', d', ht⟩, l⟩ := h2
  have e : ∀ (c d : ℕ), PB z (fun i => c * (z i + M i + 1) ^ d) := fun c d =>
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.add (PB.self z) hM) (PB.const z 1)) d)
  refine ⟨M, fun i => c * (z i + M i + 1) ^ d + c' * (z i + M i + 1) ^ d' + 1, hM,
    PB.add (PB.add (e c d) (e c' d')) (PB.const z 1), fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < M i
  · have a1 : s (i, p) ≤ c * (z i + p + 1) ^ d := hs (i, p)
    have a2 : t (i, p) ≤ c' * (z i + p + 1) ^ d' := ht (i, p)
    have b1 : c * (z i + p + 1) ^ d ≤ c * (z i + M i + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have b2 : c' * (z i + p + 1) ^ d' ≤ c' * (z i + M i + 1) ^ d' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    constructor
    · exact (k (i, p)).mono (Nat.le_succ_of_le (le_add_right (a1.trans b1)))
    · exact (l (i, p)).mono (Nat.le_succ_of_le (le_add_left (a2.trans b2)))
  · have hl : ∀ a, (f i a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

lemma getD_take (v : Bits) (c p : ℕ) :
    (v.take c).getD p false = (decide (p < c) && v.getD p false) := by
  by_cases h : p < c
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, decide_false, Bool.false_and]
    rw [List.getD_eq_default _ _ (by simp; omega)]

lemma getD_drop (v : Bits) (c p : ℕ) : (v.drop c).getD p false = v.getD (c + p) false := by
  simp [List.getD_eq_getElem?_getD]

lemma pb_pos_fst {g : I → ℕ} (h : PB z g) : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => g j.1) := by
  obtain ⟨c, d, k⟩ := h
  exact ⟨c, d, fun j => (k j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩

lemma PBl.pos {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => b j.1) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  exact ⟨fun j => s j.1, ⟨c, d, fun j => (hs j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩,
    fun j => k j.1⟩

lemma PS.pos {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => f j.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M j.1, fun j => s j.1, pb_pos_fst hM, pb_pos_fst hs, fun j => k j.1⟩

lemma PS.const (v : I → Bits) {M : I → ℕ} (hM : PB z M) (h : ∀ i, (v i).length ≤ M i) :
    PS D z (fun i _ => v i) := by
  refine PS.mk hM (fun i _ => h i) ?_ ?_
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < (v j.1).length))
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => (v j.1).getD j.2 false)

lemma PS.nil : PS D z (fun _ _ => []) := PS.const (fun _ => []) (PB.const z 0) (fun _ => le_rfl)

lemma PS.single {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PS D z (fun i a => [b i a]) := by
  refine PS.mk (PB.const z 1) (fun _ _ => le_rfl) ?_ ?_
  · exact PBl.congr (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < 1)))
      fun _ _ => rfl
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 = 0)))
      h.pos) fun j a => ?_
    rcases j with ⟨i, _ | p⟩ <;> simp

lemma PS.ite {b : ∀ i, (D i).α → Bool} {f g : ∀ i, (D i).α → Bits} (h : PBl D z b)
    (hf : PS D z f) (hg : PS D z g) : PS D z (fun i a => if b i a then f i a else g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  refine PS.mk (PB.add hM hM') (fun i a => ?_) ?_ ?_
  · split
    · exact (k i a).trans (by omega)
    · exact (k' i a).trans (by omega)
  · refine PBl.congr (PBl.ite h.pos (hf.pos.has (fun j => j.2)) (hg.pos.has (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp
  · refine PBl.congr (PBl.ite h.pos (hf.pos.bit (fun j => j.2)) (hg.pos.bit (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp

lemma PS.take {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).take (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => (List.length_take_le' _ _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.has (fun j => j.2))) fun j a => ?_
    simp
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.bit (fun j => j.2))) fun j a => ?_
    exact getD_take _ _ _

lemma PS.drop {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).drop (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => ?_) ?_ ?_
  · have := k i a; simp; omega
  · refine PBl.congr (hf.pos.has (fun j => c j.1 + j.2)) fun j a => ?_
    rw [List.length_drop, decide_eq_decide]; omega
  · refine PBl.congr (hf.pos.bit (fun j => c j.1 + j.2)) fun j a => ?_
    exact getD_drop _ _ _

lemma getD_append_split (u v : Bits) (p : ℕ) :
    (u ++ v).getD p false =
      if p < u.length then u.getD p false else v.getD (p - u.length) false := by
  split
  · rename_i h; rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

/-- `|f a| = l`. -/
lemma PS.isLen {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (l : I → ℕ) :
    PBl D z (fun i a => decide ((f i a).length = l i)) := by
  refine PBl.congr (PBl.and (PBl.or (PBl.const (D := D) (fun i => decide (l i = 0)))
    (hf.has (fun i => l i - 1))) (PBl.not (hf.has l))) fun i a => ?_
  rw [Bool.eq_iff_iff]; simp; omega

lemma any_eq_at {n m : ℕ} (hm : m < n) (g : ℕ → Bool) :
    (List.range n).any (fun l => decide (m = l) && g l) = g m := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨l, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]; exact h.2
  · intro h
    exact ⟨m, List.mem_range.2 hm, by simp [h]⟩

lemma PS.append {f g : ∀ i, (D i).α → Bits} (hf : PS D z f) (hg : PS D z g) :
    PS D z (fun i a => f i a ++ g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  have hT : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => M j.1 + 1) :=
    PB.add (pb_pos_fst hM) (PB.const _ 1)
  -- index (position, split)
  let ix : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I := fun x => x.1.1
  have split : ∀ (b : ∀ i, ℕ → ℕ → (D i).α → Bool),
      PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => b x.1.1 x.1.2 x.2.val a) →
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => b j.1 j.2 (f j.1 a).length a) := by
    intro b hb
    have e : PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => decide ((f x.1.1 a).length = x.2.val)) :=
      PS.isLen (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
        (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.any (D := fun j : I × ℕ => D j.1) (z := fun j => z j.1 + j.2)
      (b := fun j l a => decide ((f j.1 a).length = l) && b j.1 j.2 l a) hT
      (PBl.and e hb)) fun j a => ?_
    exact (any_eq_at (Nat.lt_succ_of_le (k j.1 a)) (fun l => b j.1 j.2 l a)).symm
  have pfst : ∀ x : Σ j : I × ℕ, Fin (M j.1 + 1), x.1.2 ≤ z x.1.1 + x.1.2 := fun x => by omega
  let E : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I × ℕ := fun x => x.1
  refine PS.mk (PB.add hM hM') (fun i a => by
    rw [List.length_append]; exact add_le_add (k i a) (k' i a)) ?_ ?_
  · refine PBl.congr (split (fun i p l a => decide (p < l) || decide (p - l < (g i a).length)) ?_)
      fun j a => ?_
    · refine PBl.or (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_
      exact PS.has (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
        (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (split (fun i p l a => if decide (p < l) then (f i a).getD p false
      else (g i a).getD (p - l) false) ?_) fun j a => ?_
    · refine PBl.ite (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_ ?_
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
          (PS.reindex (PS.pos hf) E) (fun x => x.1.2)
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
          (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [getD_append_split]; simp

/-! ## The input string -/

def Dom.str (n : ℕ) : Dom :=
  ⟨{x : Bits // x.length = n}, fun a m => a.1.getD m false, n, fun a m h =>
    List.getD_eq_default _ _ (by rw [a.2]; exact h)⟩

lemma PS.input {n : I → ℕ} (hn : PB z n) :
    PS (fun i => Dom.str (n i)) z (fun _ a => a.1) := by
  refine PS.mk hn (fun i a => le_of_eq a.2) ?_ ?_
  · refine PBl.congr (PBl.const (D := fun j : I × ℕ => Dom.str (n j.1))
      (fun j => decide (j.2 < n j.1))) fun j a => ?_
    show decide (j.2 < a.1.length) = decide (j.2 < n j.1)
    rw [a.2]
  · exact ⟨fun _ => 1, PB.const _ 1, fun j => Bl.input (Dom.str (n j.1)) j.2⟩

/-! ## `packOne` and the parser -/

lemma getD_packOne' (w : Bits) (p : ℕ) :
    (packOne w).getD p false =
      if p % 2 = 0 then decide (p / 2 < w.length) else w.getD (p / 2) false := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [getD_packOne_even]
    simp
  · rw [getD_packOne_odd]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

lemma PS.packOne {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => TightPQRepetition.Main.packOne (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk (PB.add (PB.add hM hM) (PB.const z 1)) (fun i a => ?_) ?_ ?_
  · rw [length_packOne]; have := k i a; omega
  · refine PBl.congr (PBl.or (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 = 0))) (hf.pos.has (fun j => (j.2 - 1) / 2))) fun j a => ?_
    rw [length_packOne, Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (PBl.ite (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 % 2 = 0))) (hf.pos.has (fun j => j.2 / 2))
      (hf.pos.bit (fun j => j.2 / 2))) fun j a => ?_
    rw [getD_packOne']; simp

/-- Is there a complete item? -/
def hasS : Bits → Bool
  | false :: _ => true
  | true :: _ :: r => hasS r
  | _ => false

def headS : Bits → Bits
  | true :: b :: r => if hasS r then b :: headS r else []
  | _ => []

def tailS : Bits → Bits
  | false :: r => r
  | true :: _ :: r => tailS r
  | _ => []

lemma unpackAux_eq : ∀ (x cur : Bits),
    unpackAux x cur = if hasS x then (cur.reverse ++ headS x) :: unpackAux (tailS x) [] else []
  | [], cur => by simp [unpackAux, hasS]
  | false :: r, cur => by simp [unpackAux, hasS, headS, tailS]
  | [true], cur => by simp [unpackAux, hasS]
  | true :: b :: r, cur => by
    rw [unpackAux, unpackAux_eq r (b :: cur)]
    simp only [hasS, headS, tailS]
    split
    · simp
    · rfl

lemma unpack_eq (x : Bits) : unpack x = if hasS x then headS x :: unpack (tailS x) else [] := by
  simpa [unpack] using unpackAux_eq x []

lemma headS_of_not : ∀ x : Bits, hasS x = false → headS x = [] ∧ tailS x = []
  | [], _ => by simp [headS, tailS]
  | false :: r, h => by simp [hasS] at h
  | [true], _ => by simp [headS, tailS]
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp [headS, tailS, h, (headS_of_not r h).2]

lemma headD_unpack (x : Bits) : (unpack x).headD [] = headS x := by
  rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).1]

lemma unpack_tailS (x : Bits) : unpack (tailS x) = (unpack x).tail := by
  conv_rhs => rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).2, unpack, unpackAux]

lemma unpack_iterate (k : ℕ) (x : Bits) : unpack (tailS^[k] x) = (unpack x).drop k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, unpack_tailS, List.drop_tail]

lemma item_eq (k : ℕ) (x : Bits) : headS (tailS^[k] x) = (unpack x).getD k [] := by
  rw [← headD_unpack, unpack_iterate]
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

lemma hasS_eq (x : Bits) : hasS x = decide (0 < (unpack x).length) := by
  rw [unpack_eq]; cases hasS x <;> simp

lemma has_item_eq (k : ℕ) (x : Bits) : hasS (tailS^[k] x) = decide (k < (unpack x).length) := by
  rw [hasS_eq, unpack_iterate, List.length_drop, decide_eq_decide]; omega

/-- The first marker that is `false` is at position `2 i`. -/
def foundAt (x : Bits) (i : ℕ) : Bool :=
  decide (2 * i < x.length) && !(x.getD (2 * i) false) &&
    (List.range i).all (fun l => x.getD (2 * l) false)

lemma foundAt_zero (x : Bits) : foundAt (false :: x) 0 = true := by simp [foundAt]

lemma foundAt_cons (b : Bool) (r : Bits) (i : ℕ) :
    foundAt (true :: b :: r) (i + 1) = foundAt r i := by
  have e : ∀ l, (true :: b :: r).getD (2 * (l + 1)) false = r.getD (2 * l) false := by
    intro l
    have : 2 * (l + 1) = 2 * l + 1 + 1 := by omega
    rw [this]; simp
  unfold foundAt
  rw [e, List.range_succ_eq_map, List.all_cons, List.all_map]
  have h1 : decide (2 * (i + 1) < (true :: b :: r).length) = decide (2 * i < r.length) := by
    rw [decide_eq_decide]; simp; omega
  have h2 : ((fun l => (true :: b :: r).getD (2 * l) false) ∘ Nat.succ) =
      fun l => r.getD (2 * l) false := by
    funext l; exact e l
  rw [h1, h2]; simp

lemma foundAt_iff : ∀ (x : Bits) (i : ℕ),
    foundAt x i = true ↔ hasS x = true ∧ i = (headS x).length
  | [], i => by simp [foundAt, hasS]
  | false :: r, i => by
    cases i with
    | zero => simp [foundAt_zero, hasS, headS]
    | succ i =>
      have : foundAt (false :: r) (i + 1) = false := by
        unfold foundAt
        have : (List.range (i + 1)).all (fun l => (false :: r).getD (2 * l) false) = false := by
          rw [List.all_eq_false]
          exact ⟨0, by simp, by simp⟩
        rw [this, Bool.and_false]
      simp [this, headS]
  | [true], i => by
    cases i with
    | zero => simp [foundAt, hasS]
    | succ i => simp [foundAt, hasS]
  | true :: b :: r, i => by
    cases i with
    | zero =>
      have : foundAt (true :: b :: r) 0 = false := by simp [foundAt]
      simp only [this, hasS, headS, Bool.false_eq_true, false_iff, not_and]
      intro h
      simp [h]
    | succ i =>
      rw [foundAt_cons, foundAt_iff r i]
      simp only [hasS, headS]
      constructor
      · rintro ⟨h1, h2⟩; simp [h1, h2]
      · rintro ⟨h1, h2⟩; simp [h1] at h2; exact ⟨h1, h2⟩

lemma headS_tailS_spec : ∀ x : Bits, hasS x = true →
    x = TightPQRepetition.Main.packOne (headS x) ++ tailS x
  | [], h => by simp [hasS] at h
  | false :: r, _ => by simp [headS, tailS, TightPQRepetition.Main.packOne]
  | [true], h => by simp [hasS] at h
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp only [headS, tailS, h, if_true]
    conv_lhs => rw [headS_tailS_spec r h]
    simp [TightPQRepetition.Main.packOne]

lemma headS_length_lt (x : Bits) (h : hasS x = true) : 2 * (headS x).length < x.length := by
  have := congrArg List.length (headS_tailS_spec x h)
  rw [List.length_append, length_packOne] at this
  omega

lemma length_headS_le (x : Bits) : (headS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).1]
  · have := headS_length_lt x h; omega

lemma length_tailS_le (x : Bits) : (tailS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).2]
  · have := congrArg List.length (headS_tailS_spec x h)
    rw [List.length_append] at this
    omega

lemma any_found (x : Bits) {M : ℕ} (hM : x.length ≤ M) (g : ℕ → Bool) :
    (List.range M).any (fun i => foundAt x i && g i) = (hasS x && g (headS x).length) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, foundAt_iff, List.mem_range]
  constructor
  · rintro ⟨i, _, ⟨h1, rfl⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    have := headS_length_lt x h1
    exact ⟨_, by omega, ⟨h1, rfl⟩, h2⟩

lemma PBl.foundAt {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) (hc : PB z c) :
    PBl D z (fun i a => foundAt (f i a) (c i)) := by
  refine PBl.and (PBl.and (hf.has (fun i => 2 * c i)) (PBl.not (hf.bit (fun i => 2 * c i)))) ?_
  refine PBl.all (b := fun i l a => (f i a).getD (2 * l) false) hc ?_
  exact PS.bit (PS.reindex hf (fun x : Σ i, Fin (c i) => x.1)) (fun x => 2 * x.2.val)

/-- A search over the possible positions of the first terminator. -/
lemma PBl.anyFound {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    (g : ∀ i, ℕ → (D i).α → Bool)
    (hg : ∀ M : I → ℕ, PB z M →
      PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x a => g x.1 x.2.val a)) :
    PBl D z (fun i a => hasS (f i a) && g i (headS (f i a)).length a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hfound : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => Dev.L37.foundAt (f x.1 a) x.2.val) := by
    obtain ⟨c, d, hb⟩ := hM
    have hf' : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
      PS.reindex hf (fun x : Σ i, Fin (M i) => x.1)
    refine PBl.foundAt (f := fun x : Σ i, Fin (M i) => f x.1) hf' (fun x => x.2.val)
      ⟨c, d, fun x => ?_⟩
    exact le_trans (le_of_lt x.2.2) (hb x.1)
  refine PBl.congr (PBl.any (b := fun i l a => Dev.L37.foundAt (f i a) l && g i l a) hM
    (PBl.and hfound (hg M hM))) fun i a => ?_
  exact (any_found (f i a) (k i a) (fun l => g i l a)).symm

lemma PBl.hasS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PBl D z (fun i a => Dev.L37.hasS (f i a)) := by
  refine PBl.congr (PBl.anyFound hf (fun _ _ _ => true) fun M _ => ?_) fun i a => by simp
  exact PBl.const (D := fun x : Σ i, Fin (M i) => D x.1) (fun _ => true)

lemma PS.headS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.headS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hpres : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (Dev.L37.headS (f j.1 a)).length)) := by
    refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l _ => decide (j.2 < l)) fun M _ => ?_) fun j a => ?_
    · exact PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))
    · cases h : Dev.L37.hasS (f j.1 a)
      · simp [(headS_of_not _ h).1]
      · simp
  refine PS.mk hM (fun i a => (length_headS_le _).trans (k i a)) hpres ?_
  refine PBl.congr (PBl.and hpres (hf.pos.bit (fun j => 2 * j.2 + 1))) fun j a => ?_
  have key : ∀ (x : Bits) (p : ℕ), (Dev.L37.headS x).getD p false =
      (decide (p < (Dev.L37.headS x).length) && x.getD (2 * p + 1) false) := by
    intro x p
    by_cases hp : p < (Dev.L37.headS x).length
    · have hh : Dev.L37.hasS x = true := by
        cases h : Dev.L37.hasS x
        · simp [(headS_of_not _ h).1] at hp
        · rfl
      simp only [hp, decide_true, Bool.true_and]
      conv_rhs => rw [headS_tailS_spec x hh]
      rw [List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]
    · simp only [hp, decide_false, Bool.false_and]
      rw [List.getD_eq_default _ _ (by omega)]
  exact key _ _

lemma PS.tailS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.tailS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have len : ∀ (x : Bits) (p : ℕ), decide (p < (Dev.L37.tailS x).length) =
      (Dev.L37.hasS x && decide (p + (2 * (Dev.L37.headS x).length + 1) < x.length)) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · have := congrArg List.length (headS_tailS_spec x h)
      rw [List.length_append, length_packOne] at this
      rw [Bool.true_and, decide_eq_decide]; omega
  have bit : ∀ (x : Bits) (p : ℕ), (Dev.L37.tailS x).getD p false =
      (Dev.L37.hasS x && x.getD (p + (2 * (Dev.L37.headS x).length + 1)) false) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · rw [Bool.true_and]
      conv_rhs => arg 1; rw [headS_tailS_spec x h]
      rw [List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne]
      congr 1
      omega
  refine PS.mk hM (fun i a => (length_tailS_le _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => decide (j.2 + (2 * l + 1) < (f j.1 a).length)) fun M _ => ?_)
      fun j a => len _ _
    exact PS.has (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => (f j.1 a).getD (j.2 + (2 * l + 1)) false) fun M _ => ?_)
      fun j a => bit _ _
    exact PS.bit (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))

/-! ## Calling a given circuit family -/

lemma PBl.callBit {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) (q : I → ℕ) :
    PBl D z (fun i a => (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false) := by
  obtain ⟨M0, t, hM0, ht, k⟩ := id hf
  -- the effective width
  set M : I → ℕ := fun i => min (M0 i) (Mb i) with hMdef
  have hM : PB z M := PB.le hM0 fun i => Nat.min_le_left _ _
  have hlen : ∀ i a, (f i a).length ≤ M i := fun i a => le_min ((k i).1 a) (hb i a)
  have hone : ∀ (x : Σ i, Fin (M i + 1)), ∃ F : (ℕ → Bool) → List Bool,
      Net F (s x.1 * (s x.1 + 1)) ∧ ∀ y : Bits, y.length = x.2.val →
        (TightPQRepetition.Main.packOne (g x.1 y)).length ≤ s x.1 ∧
        ∀ j, (F (inp y)).getD j false = (TightPQRepetition.Main.packOne (g x.1 y)).getD j false :=
    fun x => net_of_computedBySize (hg x.1 _
      ((Nat.le_of_lt_succ x.2.2).trans (Nat.min_le_right _ _)))
  choose F hF hFv using hone
  have joint : ∀ i, ∃ G : (ℕ → Bool) → List Bool, Net G (M i * t i) ∧
      ∀ a, G ((D i).w a) = List.ofFn (fun p : Fin (M i) => (f i a).getD p false) := fun i =>
    net_joint (M i) (fun p a => (f i a).getD p false) (t i) (fun p _ => (((k i).2 p)).2)
  choose G hG hGv using joint
  have hrun : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
      (fun x a => (TightPQRepetition.Main.packOne (g x.1 (f x.1 a))).getD (q x.1) false &&
        decide ((f x.1 a).length = x.2.val)) := by
    have h1 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => (F x (fun j => (G x.1 ((D x.1).w a)).getD j false)).getD (q x.1) false) := by
      refine ⟨fun x => M x.1 * t x.1 + s x.1 * (s x.1 + 1) + 1,
        PB.comp (PB.add (PB.add (PB.mul hM ht) (PB.mul hs (PB.add hs (PB.const z 1))))
          (PB.const z 1)) (fun x : Σ i, Fin (M i + 1) => x.1), fun x => ?_⟩
      exact ⟨_, Net.get (Net.comp (hG x.1) (hF x)) (q x.1), fun a => rfl⟩
    have h2 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => decide ((f x.1 a).length = x.2.val)) :=
      PS.isLen (f := fun x : Σ i, Fin (M i + 1) => f x.1)
        (PS.reindex hf (fun x : Σ i, Fin (M i + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.and h1 h2) fun x a => ?_
    by_cases h : (f x.1 a).length = x.2.val
    · simp only [h, decide_true, Bool.and_true]
      have e : (fun j => (G x.1 ((D x.1).w a)).getD j false) = inp (f x.1 a) := by
        funext j
        rw [hGv]
        unfold inp
        by_cases hj : j < M x.1
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
        · rw [List.getD_eq_default _ _ (by simpa using hj),
            List.getD_eq_default _ _ ((hlen x.1 a).trans (by omega))]
      rw [e]
      exact ((hFv x _ h).2 _).symm
    · simp [h]
  refine PBl.congr (PBl.any (T := fun i => M i + 1) (b := fun i l a =>
    (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false &&
      decide ((f i a).length = l)) (PB.add hM (PB.const z 1)) hrun) fun i a => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · intro h
    refine ⟨(f i a).length, List.mem_range.2 (Nat.lt_succ_of_le (hlen i a)), ?_⟩
    rw [h, decide_eq_true rfl]; rfl
  · rintro ⟨l, _, h⟩
    rw [Bool.and_eq_true] at h
    exact h.1

lemma PS.call {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) :
    PS D z (fun i a => g i (f i a)) := by
  have hlenS : ∀ i a, (g i (f i a)).length ≤ s i := by
    intro i a
    obtain ⟨_, _, hsz⟩ := net_of_computedBySize (hg i _ (hb i a))
    have := (hsz _ rfl).1
    rw [length_packOne] at this; omega
  have key : ∀ (c : ℕ → ℕ),
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => (TightPQRepetition.Main.packOne (g j.1 (f j.1 a))).getD (c j.2) false) :=
    fun c => PBl.callBit (f := fun j : I × ℕ => f j.1) (PS.pos hf) (fun j => g j.1)
      (fun j => Mb j.1) (fun j => s j.1) (pb_pos_fst hs) (fun j a => hb j.1 a)
      (fun j m hm => hg j.1 m hm) (fun j => c j.2)
  refine PS.mk hs hlenS ?_ ?_
  · refine PBl.congr (key (fun p => 2 * p)) fun j a => ?_
    exact (getD_packOne_even _ _).symm
  · refine PBl.congr (key (fun p => 2 * p + 1)) fun j a => ?_
    exact (getD_packOne_odd _ _).symm

/-! ## Iteration -/

def code (W : ℕ) (v : Bits) : List Bool :=
  List.ofFn (fun p : Fin W => decide (p.val < v.length)) ++
    List.ofFn (fun p : Fin W => v.getD p.val false)

lemma length_code (W : ℕ) (v : Bits) : (code W v).length = 2 * W := by
  simp [code, two_mul]

lemma code_getD_pres (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD p false = decide (p < v.length) := by
  unfold code
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_ofFn]

lemma code_getD_data (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD (W + p) false = v.getD p false := by
  unfold code
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  simp

def Dom.ext (D : Dom) (W : ℕ) : Dom :=
  ⟨D.α × {v : Bits // v.length ≤ W},
    fun p m => if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false,
    D.n + 2 * W, fun p m h => by
      show (if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false) = false
      rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [length_code]; omega)]⟩

lemma net_first (D : Dom) (a : D.α) (x : ℕ → Bool) (hx : ∀ m < D.n, x m = D.w a m) :
    (fun m => (List.ofFn (fun i : Fin D.n => x i)).getD m false) = D.w a := by
  funext m
  by_cases h : m < D.n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    exact hx m h
  · rw [List.getD_eq_default _ _ (by simpa using h), D.hw a m (by omega)]

lemma Bl.ext {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) (W : ℕ) :
    Bl (D.ext W) (fun p => b p.1) (D.n + s) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨_, Net.comp (net_inputs D.n) h1, fun p => ?_⟩
  have := net_first D p.1 ((D.ext W).w p) (fun m hm => by
    show (if m < D.n then D.w p.1 m else _) = _
    rw [if_pos hm])
  show F _ = _
  rw [this, h2]

lemma PBl.ext {b : ∀ i, (D i).α → Bool} (h : PBl D z b) (hn : PB z (fun i => (D i).n))
    (g : J → I) (W : I → ℕ) :
    PBl (fun j => (D (g j)).ext (W (g j))) (fun j => z (g j)) (fun j p => b (g j) p.1) := by
  obtain ⟨s, hs, k⟩ := h
  exact ⟨_, PB.comp (PB.add hn hs) g, fun j => Bl.ext (k (g j)) _⟩

lemma PS.ext {f : ∀ i, (D i).α → Bits} (h : PS D z f) (hn : PB z (fun i => (D i).n))
    (g : J → I) (W : I → ℕ) :
    PS (fun j => (D (g j)).ext (W (g j))) (fun j => z (g j)) (fun j p => f (g j) p.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  refine ⟨fun j => M (g j), fun j => (D (g j)).n + s (g j), PB.comp hM g,
    PB.comp (PB.add hn hs) g, fun j => ⟨fun p => (k (g j)).1 p.1, fun q => ?_⟩⟩
  exact ⟨Bl.ext ((k (g j)).2 q).1 _, Bl.ext ((k (g j)).2 q).2 _⟩

lemma PS.state (W : J → ℕ) {z' : J → ℕ} (hW : PB z' W) (D' : J → Dom) :
    PS (fun j => (D' j).ext (W j)) z' (fun _ p => p.2.val) := by
  refine PS.mk hW (fun j p => p.2.2) ?_ ?_
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + x.2)).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_pres _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      simp; omega
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + (W x.1 + x.2))).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_data _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      show p.2.val.getD x.2 false = false
      rw [List.getD_eq_default _ _ (by omega)]

lemma net_code {D : Dom} (W : ℕ) (f : D.α → Bits) (s : ℕ)
    (h : ∀ p, Bl D (fun a => decide (p < (f a).length)) s ∧
      Bl D (fun a => (f a).getD p false) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (2 * W * s) ∧ ∀ a, F (D.w a) = code W (f a) := by
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D) W (fun p a => decide (p < (f a).length)) s
    (fun p _ => (h p).1)
  obtain ⟨G, hG, hGv⟩ := net_joint (D := D) W (fun p a => (f a).getD p false) s
    (fun p _ => (h p).2)
  refine ⟨_, (Net.append hF hG).mono (le_of_eq (by ring)), fun a => ?_⟩
  simp [code, hFv, hGv]

lemma PS.iterate (hn : PB z (fun i => (D i).n)) {T W : I → ℕ} (hT : PB z T) (hW : PB z W)
    (st : ∀ i, ℕ → (D i).α → Bits) (stp : ∀ i, ℕ → (D i).α → Bits → Bits)
    (hinit : PS D z (fun i a => st i 0 a))
    (hbound : ∀ i l a, l ≤ T i → (st i l a).length ≤ W i)
    (hstep : PS (fun j : Σ i, Fin (T i) => (D j.1).ext (W j.1)) (fun j => z j.1)
      (fun j p => stp j.1 j.2.val p.1 p.2.val))
    (heq : ∀ i l a, l < T i → st i (l + 1) a = stp i l a (st i l a)) :
    PS D z (fun i a => st i (T i) a) := by
  obtain ⟨M0, s0, hM0, hs0, k0⟩ := hinit
  obtain ⟨M1, s1, _, ⟨c, d, hs1⟩, k1⟩ := hstep
  set u : I → ℕ := fun i => c * (z i + 1) ^ d with hu
  have hub : PB z u := PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  have main : ∀ i l, l ≤ T i → ∃ F : (ℕ → Bool) → List Bool,
      Net F ((D i).n + 2 * W i * s0 i + l * ((D i).n + 2 * W i * u i)) ∧
      ∀ a, F ((D i).w a) =
        List.ofFn (fun m : Fin (D i).n => (D i).w a m) ++ code (W i) (st i l a) := by
    intro i l
    induction l with
    | zero =>
      intro _
      obtain ⟨F, hF, hFv⟩ := net_code (D := D i) (W i) (fun a => st i 0 a) (s0 i) (k0 i).2
      refine ⟨_, (Net.append (net_inputs (D i).n) hF).mono (by omega), fun a => ?_⟩
      rw [hFv]
    | succ l ih =>
      intro hl
      obtain ⟨F, hF, hFv⟩ := ih (by omega)
      let j : Σ i, Fin (T i) := ⟨i, ⟨l, by omega⟩⟩
      obtain ⟨G, hG, hGv⟩ := net_code (D := (D i).ext (W i)) (W i)
        (fun p => stp i l p.1 p.2.val) (u i) (fun q =>
          ⟨(((k1 j).2 q).1).mono (hs1 j), (((k1 j).2 q).2).mono (hs1 j)⟩)
      have hG' := Net.append (net_inputs (D i).n) hG
      refine ⟨_, (Net.comp hF hG').mono (by rw [Nat.add_mul, one_mul]; omega), fun a => ?_⟩
      let v : {v : Bits // v.length ≤ W i} := ⟨st i l a, hbound i l a (by omega)⟩
      have hw : (fun m => (F ((D i).w a)).getD m false) = ((D i).ext (W i)).w (a, v) := by
        funext m
        show _ = (if m < (D i).n then (D i).w a m else (code (W i) (st i l a)).getD _ false)
        rw [hFv]
        by_cases hm : m < (D i).n
        · rw [if_pos hm, List.getD_append _ _ _ _ (by simpa using hm),
            List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_ofFn]
        · rw [if_neg hm, List.getD_append_right _ _ _ _ (by simpa using hm), List.length_ofFn]
      rw [hw, heq i l a (by omega)]
      have h2 := hGv (a, v)
      show List.ofFn (fun m : Fin (D i).n => ((D i).ext (W i)).w (a, v) m) ++ _ = _
      rw [h2]
      congr 1
      congr 1
      funext m
      show (if m.val < (D i).n then (D i).w a m else _) = _
      rw [if_pos m.2]
  choose F hF hFv using fun i => main i (T i) le_rfl
  have hsize : PB z (fun i => (D i).n + 2 * W i * s0 i + T i * ((D i).n + 2 * W i * u i) + 1) :=
    PB.add (PB.add (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hs0))
      (PB.mul hT (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hub)))) (PB.const z 1)
  have hlen : ∀ i a, (st i (T i) a).length ≤ W i := fun i a => hbound i _ a le_rfl
  refine ⟨W, _, hW, hsize, fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < W i
  · constructor
    · refine ⟨_, Net.get (hF i) ((D i).n + p), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_pres _ _ _ hp]
    · refine ⟨_, Net.get (hF i) ((D i).n + (W i + p)), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_data _ _ _ hp]
  · have hl : ∀ a, (st i (T i) a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

/-! ## Derived operations -/

/-- A uniform width bound over a range index. -/
lemma PS.width_range {T : I → ℕ} {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    ∃ U : I → ℕ, PB z U ∧ ∀ i l a, l < T i → (f i l a).length ≤ U i := by
  obtain ⟨M, _, ⟨c, d, hM⟩, _, k⟩ := hf
  refine ⟨fun i => c * (z i + 1) ^ d,
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d), fun i l a hl => ?_⟩
  exact ((k ⟨i, ⟨l, hl⟩⟩).1 a).trans (hM ⟨i, ⟨l, hl⟩⟩)

lemma PS.concat (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    PS D z (fun i a => (List.range (T i)).flatMap (fun l => f i l a)) := by
  obtain ⟨U, hU, hlen⟩ := PS.width_range hf
  refine PS.iterate hn (T := T) (W := fun i => T i * U i) hT (PB.mul hT hU)
    (fun i l a => (List.range l).flatMap (fun m => f i m a)) (fun i l a v => v ++ f i l a)
    (PS.nil.congr fun i a => by simp) (fun i l a hl => ?_) ?_ (fun i l a _ => ?_)
  · rw [List.length_flatMap]
    refine le_trans (List.sum_le_card_nsmul _ (U i) fun x hx => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact hlen i m a (lt_of_lt_of_le (List.mem_range.1 hm) hl)
    · simp only [List.length_map, List.length_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hl
  · refine PS.append (PS.state (fun j : Σ i, Fin (T i) => T j.1 * U j.1)
      (PB.comp (PB.mul hT hU) (fun j : Σ i, Fin (T i) => j.1)) (fun j => D j.1)) ?_
    have hn' : PB (fun j : Σ i, Fin (T i) => z j.1) (fun j => (D j.1).n) :=
      PB.comp hn (fun j : Σ i, Fin (T i) => j.1)
    exact PS.ext (D := fun j : Σ i, Fin (T i) => D j.1) (z := fun j => z j.1)
      (f := fun j a => f j.1 j.2.val a) hf hn' (fun j => j) (fun j => T j.1 * U j.1)
  · simp [List.range_succ]

lemma PS.tails (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => Dev.L37.tailS^[k i] (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  have hb : ∀ i l a, (Dev.L37.tailS^[l] (f i a)).length ≤ M i := by
    intro i l a
    induction l with
    | zero => exact hlen i a
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact (length_tailS_le _).trans ih
  refine PS.iterate hn (T := k) (W := M) hk hM (fun i l a => Dev.L37.tailS^[l] (f i a))
    (fun _ _ _ v => Dev.L37.tailS v) hf (fun i l a _ => hb i l a) ?_
    (fun i l a _ => Function.iterate_succ_apply' _ _ _)
  exact PS.tailS (PS.state (fun j : Σ i, Fin (k i) => M j.1)
    (PB.comp hM (fun j : Σ i, Fin (k i) => j.1)) (fun j => D j.1))

lemma PS.item (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => (unpack (f i a)).getD (k i) []) :=
  (PS.headS (PS.tails hn hf hk)).congr fun _ _ => (item_eq _ _).symm

lemma PBl.hasItem (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PBl D z (fun i a => decide (k i < (unpack (f i a)).length)) :=
  (PBl.hasS (PS.tails hn hf hk)).congr fun _ _ => (has_item_eq _ _).symm

lemma PBl.leLen {f g : ∀ i, (D i).α → Bits} (hf : PS D z f) (hg : PS D z g) :
    PBl D z (fun i a => decide ((f i a).length ≤ (g i a).length)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  have h : PBl D z (fun i a => (List.range (M i)).all
      (fun l => !(decide (l < (f i a).length)) || decide (l < (g i a).length))) := by
    refine PBl.all (b := fun i l a => !(decide (l < (f i a).length)) ||
      decide (l < (g i a).length)) hM ?_
    exact PBl.or (PBl.not (PS.has (PS.reindex hf (fun x : Σ i, Fin (M i) => x.1))
      (fun x => x.2.val)))
      (PS.has (PS.reindex hg (fun x : Σ i, Fin (M i) => x.1)) (fun x => x.2.val))
  refine h.congr fun i a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro hle l _
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · intro H
    by_contra hc
    have h1 := hlen i a
    have := H (g i a).length (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    omega

lemma PS.mark {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PS D z (fun i a => if b i a then [true] else []) :=
  PS.ite h (PS.single (PBl.const (fun _ => true))) PS.nil

lemma PS.ones {k : I → ℕ} (hk : PB z k) : PS D z (fun i _ => List.replicate (k i) true) :=
  PS.const (fun i => List.replicate (k i) true) hk (fun i => by simp)

/-- A count in unary. -/
lemma flatMap_mark (l : List ℕ) (p : ℕ → Bool) :
    l.flatMap (fun j => if p j then [true] else []) = List.replicate (l.countP p) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.countP_cons]
    cases p a
    · simp
    · simp [List.replicate_succ]

lemma bitsVal_cons (b : Bool) (l : Bits) : bitsVal (b :: l) = 2 * bitsVal l + b.toNat := rfl

lemma bitsVal_drop (l : Bits) (j : ℕ) :
    bitsVal (l.drop j) = 2 * bitsVal (l.drop (j + 1)) + (l.getD j false).toNat := by
  by_cases h : j < l.length
  · rw [List.drop_eq_getElem_cons h, bitsVal_cons, List.getD_eq_getElem _ _ h]
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega),
      List.getD_eq_default _ _ (by omega)]
    rfl

lemma bitsVal_lt (l : Bits) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    rw [bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Binary to unary. -/
lemma PS.unary (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {L : I → ℕ} (hL : PB z L) (hL2 : PB z (fun i => 2 ^ L i))
    (hlen : ∀ i a, (f i a).length ≤ L i) :
    PS D z (fun i a => List.replicate (bitsVal (f i a)) true) := by
  have key := PS.iterate hn (T := L) (W := fun i => 2 ^ L i) hL hL2
    (fun i l a => List.replicate (bitsVal ((f i a).drop (L i - l))) true)
    (fun i l a v => v ++ v ++ if (f i a).getD (L i - l - 1) false then [true] else [])
    (PS.nil.congr fun i a => by
      rw [Nat.sub_zero, List.drop_eq_nil_of_le (hlen i a)]; rfl)
    (fun i l a hl => by
      rw [List.length_replicate]
      have h1 := bitsVal_lt ((f i a).drop (L i - l))
      have h2 : ((f i a).drop (L i - l)).length ≤ L i := by
        have := hlen i a; simp; omega
      exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)))
    (by
      let g : (Σ i, Fin (L i)) → I := fun x => x.1
      have hs := PS.state (fun j : Σ i, Fin (L i) => 2 ^ L j.1) (PB.comp hL2 g) (fun j => D j.1)
      refine PS.append (PS.append hs hs) (PS.mark ?_)
      have hn' : PB (fun j : Σ i, Fin (L i) => z j.1) (fun j => (D j.1).n) := PB.comp hn g
      have h1 : PBl (fun j : Σ i, Fin (L i) => D j.1) (fun j => z j.1)
          (fun j a => (f j.1 a).getD (L j.1 - j.2.val - 1) false) :=
        PS.bit (PS.reindex hf g) (fun j => L j.1 - j.2.val - 1)
      exact PBl.ext h1 hn' (fun j => j) (fun j => 2 ^ L j.1))
    (fun i l a hl => by
      have e : L i - (l + 1) = L i - l - 1 := by omega
      have e' : L i - l - 1 + 1 = L i - l := by omega
      rw [e, bitsVal_drop, e']
      cases (f i a).getD (L i - l - 1) false
      · simp [two_mul]
      · simp [two_mul, List.replicate_succ'])
  refine key.congr fun i a => ?_
  simp

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Circuits for the encrypted verifier `V̂`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

/-! ## `pack` and `unpack` -/

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (a : Bits) (l : List Bits) :
    pack (a :: l) = TightPQRepetition.Main.packOne a ++ pack l := by
  simp [pack]

lemma hasS_packOne (a r : Bits) :
    hasS (TightPQRepetition.Main.packOne a ++ r) = true ∧
      headS (TightPQRepetition.Main.packOne a ++ r) = a ∧
      tailS (TightPQRepetition.Main.packOne a ++ r) = r := by
  induction a with
  | nil => simp [TightPQRepetition.Main.packOne, hasS, headS, tailS]
  | cons b a ih =>
    have e : TightPQRepetition.Main.packOne (b :: a) ++ r =
        true :: b :: (TightPQRepetition.Main.packOne a ++ r) := by
      simp [TightPQRepetition.Main.packOne]
    rw [e]
    simp only [hasS, headS, tailS, ih.1, if_true, ih.2.1, ih.2.2, and_self]

lemma unpack_nil : unpack [] = [] := rfl

lemma unpack_packOne_append (a r : Bits) :
    unpack (TightPQRepetition.Main.packOne a ++ r) = a :: unpack r := by
  obtain ⟨h1, h2, h3⟩ := hasS_packOne a r
  rw [unpack_eq, h1, h2, h3, if_pos rfl]

lemma unpack_pack_append (l : List Bits) (r : Bits) : unpack (pack l ++ r) = l ++ unpack r := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih => rw [pack_cons, List.append_assoc, unpack_packOne_append, ih]; rfl

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  have := unpack_pack_append l []
  simpa [unpack_nil] using this

lemma length_pack_le (l : List Bits) (c : ℕ) (h : ∀ a ∈ l, a.length ≤ c) :
    (pack l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih =>
    rw [pack_cons, List.length_append, length_packOne, List.length_cons, Nat.add_mul, one_mul]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    omega

lemma length_unpack_le (x : Bits) : (unpack x).length ≤ x.length := by
  suffices ∀ n (x : Bits), x.length ≤ n → (unpack x).length ≤ x.length from this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [unpack_nil]
  | succ n ih =>
    intro x hx
    rw [unpack_eq]
    cases hs : hasS x
    · simp
    · have h1 := congrArg List.length (headS_tailS_spec x hs)
      rw [List.length_append, length_packOne] at h1
      have := ih (tailS x) (by omega)
      simp only [if_true, List.length_cons]
      omega

lemma flatMap_range_guard (m N : ℕ) (h : m ≤ N) (F : ℕ → Bits) :
    (List.range N).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append]
  have h1 : (List.range m).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_range.1 hj]
  have h2 : ((List.range d).map (m + ·)).flatMap (fun j => if decide (j < m) then F j else []) =
      [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
    simp
  rw [h1, h2, List.append_nil]

lemma pack_map_range (k : ℕ) (g : ℕ → Bits) :
    pack ((List.range k).map g) =
      (List.range k).flatMap (fun j => TightPQRepetition.Main.packOne (g j)) := by
  simp [pack, List.flatMap_map]

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_poly {s : ℕ → ℕ} (hs : PolyBound s) {g : I → ℕ} (hg : PB z g) :
    ∃ h : I → ℕ, PB z h ∧ ∀ i m, m ≤ g i → s m ≤ h i := by
  obtain ⟨P, hP⟩ := hs
  refine ⟨fun i => P.eval (g i), PB.polyBound (polyBound_eval P) hg (fun i => le_rfl),
    fun i m hm => (hP m).trans (eval_mono P hm)⟩

lemma pb_of_le_poly {s : ℕ → ℕ} (hs : PolyBound s) {g h : I → ℕ} (hg : PB z g)
    (e : ∀ i, ∃ m, m ≤ g i ∧ h i ≤ s m) : PB z h := by
  obtain ⟨u, hu, k⟩ := pb_poly hs hg
  refine PB.le hu fun i => ?_
  obtain ⟨m, hm, hh⟩ := e i
  exact hh.trans (k i m hm)

/-- Calling a polynomial-size family whose size depends on a parameter plus the input length. -/
lemma PS.callPoly {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) {s : ℕ → ℕ}
    (hs : PolyBound s) {p : I → ℕ} (hp : PB z p)
    (hg : ∀ i m, ComputedBySize (g i) m (s (p i + m))) : PS D z (fun i a => g i (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  obtain ⟨u, hu, k⟩ := pb_poly hs (PB.add hp hM)
  refine PS.call hf g M u hu hlen fun i m hm => ?_
  exact computedBySize_mono (hg i m) (k i _ (by omega))

/-- From the calculus to `ComputedBySize`. -/
lemma computed_of_PS {n : I → ℕ} {f : I → Bits → Bits}
    (h : PS (fun i => Dom.str (n i)) z (fun i a => f i a.1)) :
    ∃ S : I → ℕ, PB z S ∧ ∀ i, ComputedBySize (f i) (n i) (S i) := by
  have h' := PS.packOne h
  obtain ⟨M, s, hM, hs, k⟩ := h'
  refine ⟨fun i => M i * (M i * s i + 2) + M i, PB.add (PB.mul hM (PB.add (PB.mul hM hs)
    (PB.const z 2))) hM, fun i => ?_⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := Dom.str (n i)) (M i)
    (fun p a => (TightPQRepetition.Main.packOne (f i a.1)).getD p false) (s i)
    (fun p _ => ((k i).2 p).2)
  refine computedBySize_of_net (L := M i) hF fun x hx => ?_
  let a : (Dom.str (n i)).α := ⟨x, hx⟩
  have e : (Dom.str (n i)).w a = inp x := rfl
  have hl := (k i).1 a
  refine ⟨hl, fun p hp => ?_⟩
  rw [← e, hFv a, List.getD_eq_getElem (List.ofFn _) _ (by simpa using hp), List.getElem_ofFn]

/-! ## The encrypted verifier -/

section Hat

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

include hE in
lemma gen_PS {lam : I → ℕ} (hlam : PB z lam) {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => pack [(E.gen (lam i) (f i a)).1, (E.gen (lam i) (f i a)).2]) := by
  obtain ⟨_, _, _, _, _, _, ⟨s, hs, hg⟩, _, _⟩ := hE
  exact PS.callPoly hf (fun i x => pack [(E.gen (lam i) x).1, (E.gen (lam i) x).2]) hs hlam
    (fun i m => hg (lam i) m)

include hE in
lemma dec_PS {lam : I → ℕ} (hlam : PB z lam) {sk ct : ∀ i, (D i).α → Bits} (h1 : PS D z sk)
    (h2 : PS D z ct) : PS D z (fun i a => E.dec (lam i) (sk i a) (ct i a)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨s, hs, hg⟩⟩ := hE
  have hin := PS.append (PS.packOne h1) (PS.packOne h2)
  refine (PS.callPoly hin (fun i x => E.dec (lam i) ((unpack x).getD 0 []) ((unpack x).getD 1 []))
    hs hlam (fun i m => hg (lam i) m)).congr fun i a => ?_
  have e : TightPQRepetition.Main.packOne (sk i a) ++ TightPQRepetition.Main.packOne (ct i a) =
      pack [sk i a, ct i a] := by simp [pack]
  simp [e, unpack_pack]

include hV in
lemma query_PS {lam j : I → ℕ} (hlam : PB z lam) (hj : PB z j) {r A : ∀ i, (D i).α → Bits}
    (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, A i a = pack (as i a)) :
    PS D z (fun i a => V.query (lam i) (r i a) (j i) (as i a)) := by
  obtain ⟨_, _, _, _, ⟨s, hs, hg⟩, _⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  refine (PS.callPoly hin (fun i x => V.query (lam i) ((unpack x).headD []) (j i) (unpack x).tail)
    hs (PB.add hlam hj) (fun i m => hg (lam i) (j i) m)).congr fun i a => ?_
  rw [hA, unpack_packOne_append, unpack_pack]
  rfl

include hV in
lemma verdict_PS {lam : I → ℕ} (hlam : PB z lam) {r T : ∀ i, (D i).α → Bits}
    (τ : ∀ i, (D i).α → List (Bits × Bits)) (h1 : PS D z r) (h2 : PS D z T)
    (hT : ∀ i a, T i a = pack (flattenPairs (τ i a))) :
    PBl D z (fun i a => V.verdict (lam i) (r i a) (τ i a)) := by
  obtain ⟨_, _, _, _, _, ⟨s, hs, hg⟩⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  have h := PS.callPoly hin (fun i x => [V.verdict (lam i) ((unpack x).headD [])
    (pairUp (unpack x).tail)]) hs hlam (fun i m => hg (lam i) m)
  refine (PS.bit h (fun _ => 0)).congr fun i a => ?_
  have pu : ∀ l : List (Bits × Bits), pairUp (flattenPairs l) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      show pairUp (p.1 :: p.2 :: flattenPairs l) = p :: l
      rw [pairUp, ih]
  rw [hT, unpack_packOne_append, unpack_pack]
  simp [pu]

/-- The decrypting key of round `l`. -/
noncomputable def skOf (lam : ℕ) (r : Bits) (l : ℕ) : Bits := (hatKeys E V lam r l).2

include hE in
lemma keys_PS {lam l : I → ℕ} (hlam : PB z lam) {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => pack [(hatKeys E V (lam i) (r i a) (l i)).1,
      (hatKeys E V (lam i) (r i a) (l i)).2]) := by
  have hblk : PS D z (fun i a => genPart E (lam i)
      (blockAt E V (lam i) (l i) (hatBlocks V (lam i) (r i a)))) :=
    PS.take (PS.take (PS.drop (PS.drop h (fun i => V.coins (lam i)))
      (fun i => blocksBefore E V (lam i) (l i))) (fun i => blockLen E V (lam i) (l i)))
      (fun i => E.genCoins (lam i))
  exact gen_PS E hE hlam hblk

include hE in
lemma sk_PS (hn : PB z (fun i => (D i).n)) {lam l : I → ℕ} (hlam : PB z lam)
    {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => skOf E V (lam i) (r i a) (l i)) := by
  refine (PS.item hn (keys_PS E V hE (l := l) hlam h) (k := fun _ => 1) (PB.const z 1)).congr
    fun i a => ?_
  rw [unpack_pack]; rfl

include hE in
/-- The decrypted answers, packed. -/
lemma plain_PS (hn : PB z (fun i => (D i).n)) {lam : I → ℕ} (hlam : PB z lam)
    {r A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => pack (plainAnswers E V (lam i) (r i a) (as i a))) := by
  obtain ⟨M, hM, hlen⟩ := h2.width
  let g : (Σ i, Fin (M i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hlam' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => lam x.1) := PB.comp hlam g
  have hidx : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hsk : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => skOf E V (lam x.1) (r x.1 a) x.2.val) :=
    sk_PS (D := fun x : Σ i, Fin (M i) => D x.1) E V hE hn' (l := fun x => x.2.val) hlam'
      (r := fun x => r x.1) (PS.reindex h1 g)
  have hit : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => (unpack (A x.1 a)).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1) (PS.reindex h2 g)
      hidx
  have hguard : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h2 g) hidx
  have hbody := PS.ite hguard (PS.packOne (dec_PS E hE hlam' hsk hit)) PS.nil
  have := PS.concat hn hM (f := fun i l a => if decide (l < (unpack (A i a)).length) then
    TightPQRepetition.Main.packOne (E.dec (lam i) (skOf E V (lam i) (r i a) l)
      ((unpack (A i a)).getD l [])) else []) hbody
  refine this.congr fun i a => ?_
  have hle : (as i a).length ≤ M i := by
    rw [← hA i a]; exact (length_unpack_le _).trans (hlen i a)
  simp only [hA]
  rw [flatMap_range_guard _ _ hle]
  have e : plainAnswers E V (lam i) (r i a) (as i a) =
      (List.range (as i a).length).map
        (fun l => E.dec (lam i) (skOf E V (lam i) (r i a) l) ((as i a).getD l [])) := by
    unfold plainAnswers
    refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < (as i a).length := by simpa using h1
    simp [skOf, hl]
  rw [e, pack_map_range]

include hV in
lemma qLen_bound : ∃ s : ℕ → ℕ, PolyBound s ∧ ∀ lam j, V.qLen lam j ≤ s (lam + j) := by
  obtain ⟨_, _, _, hlen, ⟨s, hs, hg⟩, _⟩ := hV
  refine ⟨s, hs, fun lam j => ?_⟩
  obtain ⟨L, C, hL, _, h⟩ := hg lam j 0
  have := (h [] rfl).1
  rw [length_packOne] at this
  have e : (V.query lam ((unpack []).headD []) j (unpack []).tail).length = V.qLen lam j :=
    hlen _ _ _ _
  change 2 * (V.query lam ((unpack []).headD []) j (unpack []).tail).length + 1 ≤ L at this
  simp only [Nat.add_zero] at hL
  omega

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

variable {E V}

variable (P : Polynomial ℕ)

variable (E V)

variable {E V}

variable (E V)

variable {E V}

/-- A key chain has polynomially many bits. -/
lemma chain_bound (hE : E.IsEfficient) (hV : V.IsEfficient) :
    ∃ C : ℕ → ℕ, PolyBound C ∧ Monotone C ∧ ∀ lam, chainCoins E V lam ≤ C lam := by
  obtain ⟨sq, ⟨Q, hQ⟩, hq⟩ := qLen_bound V hV
  obtain ⟨_, ⟨Sk, hSk⟩, ⟨G, hG⟩, ⟨s, ⟨Se, hSe⟩, hs⟩, _, _, _, _, _⟩ := hE
  obtain ⟨⟨R, hR⟩, _⟩ := hV
  let T : Polynomial ℕ := R * (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
    Se.comp (Polynomial.X + Sk))
  refine ⟨fun n => T.eval n, polyBound_eval T, fun a b h => eval_mono T h, fun lam => ?_⟩
  have hbl : ∀ l ∈ (List.range (V.rounds lam)).map (blockLen E V lam),
      l ≤ (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
        Se.comp (Polynomial.X + Sk)).eval lam := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have hl' := List.mem_range.1 hl
    have e1 : E.encCoins lam (V.qLen lam l) ≤
        (Se.comp (Polynomial.X + Q.comp (Polynomial.X + R))).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_comp]
      refine Nat.add_le_add_left ((hq lam l).trans ((hQ _).trans (eval_mono _ ?_))) _
      rw [Polynomial.eval_add, Polynomial.eval_X]
      have := hR lam
      omega
    have e2 : E.encCoins lam (E.skLen lam) ≤ (Se.comp (Polynomial.X + Sk)).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X]
      exact Nat.add_le_add_left (hSk lam) _
    have e3 := hG lam
    unfold blockLen
    simp only [Polynomial.eval_add]
    split <;> omega
  unfold chainCoins blocksBefore
  refine (List.sum_le_card_nsmul _ _ hbl).trans ?_
  simp only [List.length_map, List.length_range, smul_eq_mul, T, Polynomial.eval_mul]
  exact Nat.mul_le_mul_right _ (hR lam)

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The preprocessor `T` of Lemma 3.7 and its circuits. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT TightPQRepetition.Main.PreImpl

section Params

variable (E : EncScheme) (V : Verifier)

/-! ## State invariants -/

structure St.Ok (i : PreIndex) (s : St) (b : ℕ) : Prop where
  mask : s.mask.length ≤ i.k
  t : s.t ≤ i.t
  c : s.c ≤ b
  Rlen : s.R.length = i.k
  R : ∀ r ∈ s.R, r.length ≤ vcI V i

lemma init_ok (i : PreIndex) : St.Ok V i (init i) 0 :=
  ⟨by simp [init], le_rfl, le_rfl, by simp [init], fun r hr => by
    simp [init, List.mem_replicate] at hr; simp [hr.2]⟩

lemma newR_ok {i : PreIndex} {s : St} {b : ℕ} (h : St.Ok V i s b) {cand : Bits}
    (hc : cand.length ≤ vcI V i) : ∀ r ∈ newR i s cand, r.length ≤ vcI V i := by
  intro r hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr
  split
  · exact hc
  · by_cases hj : j < s.R.length
    · rw [List.getD_eq_getElem _ _ hj]; exact h.R _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; simp

lemma step_ok {i : PreIndex} {aν aε : ℕ} {s : St} {b : ℕ} (h : St.Ok V i s b) {cand : Bits}
    (hc : cand.length ≤ vcI V i) (recs : List Rec) :
    St.Ok V i (step E V i aν aε s cand recs) (b + 1) := by
  have hR := newR_ok V h hc
  have h1 : (newMask i s).length ≤ i.k := by simp [newMask]
  have h2 : (newR i s cand).length = i.k := by simp [newR]
  unfold step
  split
  · exact ⟨h.mask, h.t, h.c.trans (Nat.le_succ _), h.Rlen, h.R⟩
  split
  · exact ⟨h1, h.t, Nat.zero_le _, h2, hR⟩
  split
  · exact ⟨h1, (Nat.sub_le _ _).trans h.t, Nat.zero_le _, h2, hR⟩
  · exact ⟨h.mask, h.t, Nat.succ_le_succ h.c, h.Rlen, h.R⟩

lemma stateAt_ok (i : PreIndex) (x : Bits) (b : ℕ) : St.Ok V i (stateAt E V i x b) b := by
  induction b with
  | zero => exact init_ok V i
  | succ b ih =>
    exact step_ok E V ih (List.length_take_le _ _) _

end Params

/-! ## Circuits -/

section Circuits

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_idx {T : I → ℕ} (hT : PB z T) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => x.2.val) := by
  obtain ⟨c, d, k⟩ := hT
  exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩

lemma pb_sg {T g : I → ℕ} (hg : PB z g) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => g x.1) :=
  PB.comp hg (fun x : Σ i, Fin (T i) => x.1)

lemma PS.sg {T : I → ℕ} {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
  PS.reindex h (fun x : Σ i, Fin (T i) => x.1)

/-- Counting in unary over a range. -/
lemma count_PS (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    (p : ∀ i, ℕ → (D i).α → Bool)
    (hp : PBl (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x a => p x.1 x.2.val a)) :
    PS D z (fun i a => List.replicate ((List.range (T i)).countP (fun j => p i j a)) true) := by
  have := PS.concat hn hT (f := fun i l a => if p i l a then [true] else []) (PS.mark hp)
  exact this.congr fun i a => (flatMap_mark _ _).symm

lemma inTail_PS {mask : ∀ i, (D i).α → Bits} (h : PS D z mask) {j : I → ℕ} (hj : PB z j) :
    PBl D z (fun i a => inTail (mask i a) (j i)) ∧
      PBl D z (fun i a => isFirst (mask i a) (j i)) := by
  have h1 : PBl D z (fun i a => (mask i a).getD (j i) false) := PS.bit h j
  have h2 : PBl D z (fun i a => (List.range (j i)).any (fun l => (mask i a).getD l false)) :=
    PBl.any (b := fun i l a => (mask i a).getD l false) hj
      (PS.bit (PS.sg (T := j) h) (fun x => x.2.val))
  exact ⟨PBl.and h1 h2, PBl.and h1 (PBl.not h2)⟩

include hV in
lemma pb_vc {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.coins (lam i)) :=
  pb_of_le_poly (g := lam) hV.2.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hV in
lemma pb_rounds {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.rounds (lam i)) :=
  pb_of_le_poly (g := lam) hV.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hE hV in
lemma accJ_PS (hn : PB z (fun i => (D i).n)) (ix : I → PreIndex)
    (hlam : PB z (fun i => (ix i).lam)) {j : I → ℕ} (hj : PB z j)
    {r A : ∀ i, (D i).α → Bits} (hr : PS D z r) (hA : PS D z A) :
    PBl D z (fun i a => accJ E V (ix i) (j i) (r i a) (A i a)) := by
  set lam : I → ℕ := fun i => (ix i).lam with hl
  set m : I → ℕ := fun i => V.rounds (lam i) with hm'
  have hm : PB z m := pb_rounds V hV hlam
  let rj : ∀ i, (D i).α → Bits := fun i a => coordCoins (wI E V (ix i)) (j i) (r i a)
  have hrj : PS D z rj :=
    PS.take (PS.drop hr (fun i => j i * wI E V (ix i))) (fun i => wI E V (ix i))
  let ans : ∀ i, (D i).α → List Bits := fun i a =>
    (List.range (m i)).map fun l => coordMsg (j i) ((unpack (A i a)).getD l [])
  have hans : PS D z (fun i a => pack (ans i a)) := by
    have hl' := pb_idx (z := z) hm
    have h1 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) (f := fun x => A x.1) (PS.sg (T := m) hA) hl'
    have h2 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) h1 (k := fun x => j x.1) (pb_sg hj)
    have := PS.concat hn hm (f := fun i l a => TightPQRepetition.Main.packOne
      ((unpack ((unpack (A i a)).getD l [])).getD (j i) [])) (PS.packOne h2)
    refine this.congr fun i a => ?_
    simp only [ans]
    rw [pack_map_range]
    rfl
  let plain : ∀ i, (D i).α → List Bits := fun i a =>
    plainAnswers E V (lam i) (rj i a) (ans i a)
  have hplain : PS D z (fun i a => pack (plain i a)) :=
    plain_PS E V hE hn hlam ans hrj hans (fun _ _ => unpack_pack _)
  have hplen : ∀ i a, (plain i a).length = m i := by
    intro i a; simp [plain, ans, plainAnswers]
  let rq : ∀ i, (D i).α → Bits := fun i a => hatQueryCoins V (lam i) (rj i a)
  have hrq : PS D z rq := PS.take hrj (fun i => V.coins (lam i))
  -- the transcript
  let τ : ∀ i, (D i).α → List (Bits × Bits) := fun i a =>
    (List.range (m i)).map fun l =>
      (V.query (lam i) (rq i a) l ((plain i a).take l), (plain i a).getD l [])
  have hτ : PS D z (fun i a => pack (flattenPairs (τ i a))) := by
    have hl' := pb_idx (z := z) hm
    have hn' : PB (fun x : Σ i, Fin (m i) => z x.1) (fun x => (D x.1).n) := pb_sg hn
    have hpi := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
      (f := fun x a => pack (plain x.1 a)) (PS.sg (T := m) hplain) hl'
    have htake : PS (fun x : Σ i, Fin (m i) => D x.1) (fun x => z x.1)
        (fun x a => pack ((plain x.1 a).take x.2.val)) := by
      have hn'' : PB (fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => z y.1.1)
          (fun y => (D y.1.1).n) := pb_sg (T := fun x : Σ i, Fin (m i) => x.2.val) hn'
      have h3 := PS.item (D := fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => D y.1.1)
        (z := fun y => z y.1.1) hn'' (f := fun y a => pack (plain y.1.1 a))
        (PS.sg (T := fun x : Σ i, Fin (m i) => x.2.val)
          (PS.sg (T := m) hplain)) (pb_idx (z := fun x : Σ i, Fin (m i) => z x.1) hl')
      have := PS.concat (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
        (T := fun x => x.2.val) hl' (f := fun x l a => TightPQRepetition.Main.packOne
          ((unpack (pack (plain x.1 a))).getD l [])) (PS.packOne h3)
      refine this.congr fun x a => ?_
      have hle : x.2.val ≤ (plain x.1 a).length := by rw [hplen]; exact le_of_lt x.2.2
      simp only [unpack_pack]
      have e : (plain x.1 a).take x.2.val =
          (List.range x.2.val).map (fun l => (plain x.1 a).getD l []) := by
        refine List.ext_getElem (by simp; omega) fun l h1 h2 => ?_
        have : l < (plain x.1 a).length := by simp at h1; omega
        simp [this]
      rw [e, pack_map_range]
    have hq := query_PS (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) V hV
      (lam := fun x => lam x.1) (j := fun x => x.2.val) (pb_sg hlam) hl'
      (r := fun x => rq x.1) (fun x a => (plain x.1 a).take x.2.val) (PS.sg (T := m) hrq) htake
      (fun _ _ => rfl)
    have := PS.concat hn hm (f := fun i l a =>
      TightPQRepetition.Main.packOne (V.query (lam i) (rq i a) l ((plain i a).take l)) ++
        TightPQRepetition.Main.packOne ((unpack (pack (plain i a))).getD l []))
      (PS.append (PS.packOne hq) (PS.packOne hpi))
    refine this.congr fun i a => ?_
    have hu : ∀ l : List Bits, unpack (l.flatMap TightPQRepetition.Main.packOne) = l := unpack_pack
    simp only [τ, flattenPairs, pack, List.flatMap_assoc, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hu]
  have hv := verdict_PS V hV hlam τ hrq hτ (fun _ _ => rfl)
  refine hv.congr fun i a => ?_
  unfold accJ
  have e1 : (tauOf V (ix i).lam (j i) (A i a)).map Prod.snd = ans i a := by
    simp [tauOf, ans, lam, m, Function.comp]
  have e2 : (tauOf V (ix i).lam (j i) (A i a)).length = m i := by simp [tauOf, m, lam]
  simp only [hatV, e1, e2]
  rfl

include hV in
lemma pb_chain (hE : E.IsEfficient) {lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => chainCoins E V (lam i)) := by
  obtain ⟨C, hC, hCm, hCb⟩ := chain_bound (E := E) (V := V) hE hV
  exact pb_of_le_poly (g := lam) hC hlam (fun _ => ⟨_, le_rfl, hCb _⟩)

end Circuits

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Efficiency of the preprocessor. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable {I : Type} {z : I → ℕ}

lemma two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
  · rw [h]; simp
  · have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
    have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- All the parameters of `T` are polynomial in `λ`, `k`, `N`. -/
structure ParamPB (z : I → ℕ) (ix : I → PreIndex) : Prop where
  lam : PB z (fun i => (ix i).lam)
  k : PB z (fun i => (ix i).k)
  N : PB z (fun i => (ix i).N)
  vc : PB z (fun i => vcI V (ix i))
  w : PB z (fun i => wI E V (ix i))
  pr : PB z (fun i => prI (ix i))
  pow : PB z (fun i => 2 ^ prI (ix i))
  pow2 : PB z (fun i => 2 ^ (prI (ix i) + 2))
  m1 : PB z (fun i => m1I (ix i))
  kb : PB z (fun i => kbI (ix i))
  m0 : PB z (fun i => m0I (ix i))
  m2 : PB z (fun i => m2I (ix i))
  qs : PB z (fun i => qsI (ix i))
  sl : PB z (fun i => slI E V (ix i))
  bs : PB z (fun i => bsI E V (ix i))
  seed : PB z (fun i => seedI E V (ix i))

include hE hV in
lemma paramPB (ix : I → PreIndex) (hlam : PB z (fun i => (ix i).lam))
    (hk : PB z (fun i => (ix i).k)) (hN : PB z (fun i => (ix i).N)) : ParamPB E V z ix := by
  have c : ∀ n : ℕ, PB z (fun _ => n) := fun n => PB.const z n
  have hvc : PB z (fun i => vcI V (ix i)) := pb_vc V hV hlam
  have hw : PB z (fun i => wI E V (ix i)) := PB.add hvc (pb_chain E V hV hE hlam)
  have hk1 : PB z (fun i => (ix i).k + 1) := PB.add hk (c 1)
  have hN1 : PB z (fun i => (ix i).N + 1) := PB.add hN (c 1)
  have harg : PB z (fun i => 80 * ((ix i).k + 1) ^ 2 * ((ix i).N + 1)) :=
    PB.mul (PB.mul (c 80) (PB.pow hk1 2)) hN1
  have hpow : PB z (fun i => 2 ^ prI (ix i)) :=
    PB.le (PB.add (PB.mul (c 2) harg) (c 1)) fun i => two_pow_size_le _
  have hpr : PB z (fun i => prI (ix i)) := PB.le hpow fun i => (Nat.lt_two_pow_self).le
  have hpow2 : PB z (fun i => 2 ^ (prI (ix i) + 2)) :=
    PB.le (PB.mul hpow (c 4)) fun i => le_of_eq (by rw [pow_add]; norm_num)
  have hm1 : PB z (fun i => m1I (ix i)) :=
    PB.mul (PB.mul (PB.mul (c 10) hk1) hN1) (PB.add (PB.add hlam hk) (c 2))
  have hkb : PB z (fun i => kbI (ix i)) := PB.mul hk hm1
  have hm0 : PB z (fun i => m0I (ix i)) :=
    PB.mul (PB.mul (PB.mul (c 25600) (PB.pow hk1 2)) (PB.pow hN1 2))
      (PB.add (PB.add hlam (PB.mul (c 16) hkb)) (c 4))
  have hm2 : PB z (fun i => m2I (ix i)) := PB.mul (PB.mul hk hpow) hm0
  have hqs : PB z (fun i => qsI (ix i)) := PB.mul hkb hm2
  have hsl : PB z (fun i => slI E V (ix i)) := PB.add (PB.mul hk hw) (PB.mul hk hpr)
  have hbs : PB z (fun i => bsI E V (ix i)) := PB.add hvc (PB.mul hm2 hsl)
  exact ⟨hlam, hk, hN, hvc, hw, hpr, hpow, hpow2, hm1, hkb, hm0, hm2, hqs, hsl, hbs,
    PB.mul hkb hbs⟩

/-! ## Pieces of a block -/

section Pieces

variable {D : I → Dom}

lemma ParamPB.sg {ix : I → PreIndex} (h : ParamPB E V z ix) (T : I → ℕ) :
    ParamPB E V (fun x : Σ i, Fin (T i) => z x.1) (fun x => ix x.1) :=
  ⟨PB.comp h.lam (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.k (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.N (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.vc (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.w (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.pr (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.pow (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.pow2 (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.m1 (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.kb (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.m0 (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.m2 (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.qs (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.sl (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.bs (fun x : Σ i, Fin (T i) => x.1),
    PB.comp h.seed (fun x : Σ i, Fin (T i) => x.1)⟩

include hE hV in
/-- The number of coordinates of `S \ {i}` that accept, compared with a threshold. -/
lemma realB_PS (hn : PB z (fun i => (D i).n)) (ix : I → PreIndex) (P : ParamPB E V z ix)
    {mask thr r A : ∀ i, (D i).α → Bits} (hmask : PS D z mask) (hthr : PS D z thr)
    (hr : PS D z r) (hA : PS D z A) (s : ∀ i, (D i).α → St) (hs : ∀ i a, (s i a).mask = mask i a)
    (t : ∀ i, (D i).α → ℕ) (ht : ∀ i a, (thr i a).length = t i a)
    (bern : ∀ i, (D i).α → Bits) :
    PBl D z (fun i a => realB E V (ix i) (s i a) (t i a) ⟨r i a, A i a, bern i a⟩) := by
  have hj := pb_idx (z := z) P.k
  have h1 := (inTail_PS (D := fun x : Σ i, Fin ((ix i).k) => D x.1) (z := fun x => z x.1)
    (PS.sg hmask) (j := fun x => x.2.val) hj).1
  have h2 := accJ_PS (D := fun x : Σ i, Fin ((ix i).k) => D x.1) (z := fun x => z x.1) E V hE hV
    (pb_sg hn) (fun x => ix x.1) (pb_sg P.lam) (j := fun x => x.2.val) hj
    (r := fun x => r x.1) (A := fun x => A x.1) (PS.sg hr) (PS.sg hA)
  have hc := count_PS hn P.k (fun i j a => inTail (mask i a) j && accJ E V (ix i) j (r i a) (A i a))
    (PBl.and h1 h2)
  refine (PBl.leLen hthr hc).congr fun i a => ?_
  simp only [realB, hs, ht, List.length_replicate]

include hV hE in
lemma refB_PS (hn : PB z (fun i => (D i).n)) (ix : I → PreIndex) (P : ParamPB E V z ix)
    {mask thr aε bern : ∀ i, (D i).α → Bits} (hmask : PS D z mask) (hthr : PS D z thr)
    (haε : PS D z aε) (hbern : PS D z bern)
    (s : ∀ i, (D i).α → St) (hs : ∀ i a, (s i a).mask = mask i a)
    (t a' : ∀ i, (D i).α → ℕ) (ht : ∀ i a, (thr i a).length = t i a)
    (ha : ∀ i a, aε i a = List.replicate (a' i a) true)
    (r A : ∀ i, (D i).α → Bits) :
    PBl D z (fun i a => refB (ix i) (s i a) (a' i a) (t i a) ⟨r i a, A i a, bern i a⟩) := by
  have hj := pb_idx (z := z) P.k
  have h1 := (inTail_PS (D := fun x : Σ i, Fin ((ix i).k) => D x.1) (z := fun x => z x.1)
    (PS.sg hmask) (j := fun x => x.2.val) hj).1
  have hu : PS (fun x : Σ i, Fin ((ix i).k) => D x.1) (fun x => z x.1)
      (fun x a => coordCoins (prI (ix x.1)) x.2.val (bern x.1 a)) :=
    PS.take (PS.drop (PS.sg hbern) (fun x => x.2.val * prI (ix x.1))) (fun x => prI (ix x.1))
  have hun := PS.unary (D := fun x : Σ i, Fin ((ix i).k) => D x.1) (z := fun x => z x.1)
    (pb_sg hn) hu (L := fun x => prI (ix x.1)) (pb_sg P.pr) (pb_sg P.pow)
    (fun x a => List.length_take_le _ _)
  have h2 := PBl.not (PBl.leLen (D := fun x : Σ i, Fin ((ix i).k) => D x.1) (z := fun x => z x.1)
    (PS.sg haε) hun)
  have hc := count_PS hn P.k (fun i j a => inTail (mask i a) j &&
    !decide ((aε i a).length ≤
      (List.replicate (bitsVal (coordCoins (prI (ix i)) j (bern i a))) true).length))
    (PBl.and h1 h2)
  refine (PBl.leLen hthr hc).congr fun i a => ?_
  simp only [refB, hs, ht, ha, List.length_replicate]
  congr 2
  refine List.countP_congr fun j _ => ?_
  simp

end Pieces

/-! ## The state -/

section State

variable (ix : I → PreIndex) (n : I → ℕ)

abbrev Din : I → Dom := fun i => Dom.str (n i)

def decSt (S : Bits) : St :=
  ⟨(unpack S).getD 0 [], ((unpack S).getD 1 []).length, ((unpack S).getD 2 []).length,
    unpack ((unpack S).getD 3 [])⟩

lemma St.enc_eq (s : St) : s.enc =
    pack [s.mask, List.replicate s.t true, List.replicate s.c true, pack s.R] := by
  simp [St.enc, pack]

lemma St.items (s : St) :
    (unpack s.enc).getD 0 [] = s.mask ∧ (unpack s.enc).getD 1 [] = List.replicate s.t true ∧
    (unpack s.enc).getD 2 [] = List.replicate s.c true ∧ (unpack s.enc).getD 3 [] = pack s.R := by
  rw [St.enc_eq, unpack_pack]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma decSt_enc (s : St) : decSt s.enc = s := by
  obtain ⟨h0, h1, h2, h3⟩ := St.items s
  unfold decSt
  rw [h0, h1, h2, h3, unpack_pack]
  simp

lemma flatMap_replicate_if (l : List ℕ) (p : ℕ → Bool) (m : ℕ) :
    l.flatMap (fun j => if p j then List.replicate m true else []) =
      List.replicate (l.countP p * m) true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.countP_cons]
    cases p a
    · simp
    · simp [List.replicate_append_replicate, Nat.add_mul, Nat.add_comm]

lemma flatMap_const_replicate (N m : ℕ) :
    (List.range N).flatMap (fun _ => List.replicate m true) = List.replicate (N * m) true := by
  have := flatMap_replicate_if (List.range N) (fun _ => true) m
  simpa using this

/-- The string version of one block of `T`. -/
noncomputable def stpS (i : PreIndex) (x : Bits) (b : ℕ) (S : Bits) : Bits :=
  let s := decSt S
  let cand := candOf E V i (seedOf x) b
  let recs := (List.range (m2I i)).map (recOf E V i x b)
  let nm := TightPQRepetition.Main.packOne (newMask i s)
  let nr := TightPQRepetition.Main.packOne (pack (newR i s cand))
  if frozen i s then S
  else if fire E V i (aνOf i x) (aεOf i x) s s.t recs then
    nm ++ TightPQRepetition.Main.packOne ((unpack S).getD 1 []) ++
      TightPQRepetition.Main.packOne [] ++ nr
  else if decide (2 ≤ s.t) && fire E V i (aνOf i x) (aεOf i x) s (s.t - 1) recs then
    nm ++ TightPQRepetition.Main.packOne (((unpack S).getD 1 []).drop 1) ++
      TightPQRepetition.Main.packOne [] ++ nr
  else TightPQRepetition.Main.packOne ((unpack S).getD 0 []) ++
    TightPQRepetition.Main.packOne ((unpack S).getD 1 []) ++
    TightPQRepetition.Main.packOne ((unpack S).getD 2 [] ++ [true]) ++
    TightPQRepetition.Main.packOne ((unpack S).getD 3 [])

lemma stpS_enc (i : PreIndex) (x : Bits) (b : ℕ) :
    stpS E V i x b (stateAt E V i x b).enc = (stateAt E V i x (b + 1)).enc := by
  obtain ⟨h0, h1, h2, h3⟩ := St.items (stateAt E V i x b)
  conv_rhs => rw [stateAt]
  unfold stpS step
  simp only [decSt_enc, h0, h1, h2, h3]
  split
  · rfl
  split
  · simp [St.enc]
  split
  · simp [St.enc, List.drop_replicate]
  · simp [St.enc, List.replicate_succ']

variable (P : ParamPB E V z ix) (hn : PB z n)

include hE hV P hn

/-- The step circuit. -/
lemma stp_PS {D : I → Dom} (hnD : PB z (fun i => (D i).n)) (x : ∀ i, (D i).α → Bits)
    (hx : PS D z x) {S : ∀ i, (D i).α → Bits} (hS : PS D z S) (b : I → ℕ) (hb : PB z b) :
    PS D z (fun i a => stpS E V (ix i) (x i a) (b i) (S i a)) := by
  have c : ∀ m : ℕ, PB z (fun _ => m) := fun m => PB.const z m
  have h0 := PS.item hnD hS (k := fun _ => 0) (c 0)
  have h1 := PS.item hnD hS (k := fun _ => 1) (c 1)
  have h2 := PS.item hnD hS (k := fun _ => 2) (c 2)
  have h3 := PS.item hnD hS (k := fun _ => 3) (c 3)
  let s : ∀ i, (D i).α → St := fun i a => decSt (S i a)
  have hseed : PS D z (fun i a => seedOf (x i a)) := PS.item hnD hx (k := fun _ => 2) (c 2)
  have haνs : PS D z (fun i a => List.replicate (aνOf (ix i) (x i a)) true) := by
    have hi := PS.take (PS.item hnD hx (k := fun _ => 0) (c 0)) (fun i => prI (ix i) + 2)
    exact PS.unary hnD hi (L := fun i => prI (ix i) + 2) (PB.add P.pr (c 2)) P.pow2
      (fun i a => List.length_take_le _ _)
  have haεs : PS D z (fun i a => List.replicate (aεOf (ix i) (x i a)) true) := by
    have hi := PS.take (PS.item hnD hx (k := fun _ => 1) (c 1)) (fun i => prI (ix i) + 2)
    exact PS.unary hnD hi (L := fun i => prI (ix i) + 2) (PB.add P.pr (c 2)) P.pow2
      (fun i a => List.length_take_le _ _)
  have hj := pb_idx (z := z) P.k
  have htail := inTail_PS (D := fun y : Σ i, Fin ((ix i).k) => D y.1) (z := fun y => z y.1)
    (PS.sg h0) (j := fun y => y.2.val) hj
  have hcand : PS D z (fun i a => candOf E V (ix i) (seedOf (x i a)) (b i)) :=
    PS.take (PS.drop hseed (fun i => b i * bsI E V (ix i))) (fun i => vcI V (ix i))
  have hnm : PS D z (fun i a => newMask (ix i) (s i a)) := by
    have := PS.concat hnD P.k (f := fun i l a => [inTail ((unpack (S i a)).getD 0 []) l])
      (PS.single htail.1)
    refine this.congr fun i a => ?_
    show (List.range (ix i).k).map _ = _
    rw [List.map_eq_flatMap]
    rfl
  have hnr : PS D z (fun i a => pack (newR (ix i) (s i a)
      (candOf E V (ix i) (seedOf (x i a)) (b i)))) := by
    have hR := PS.item (D := fun y : Σ i, Fin ((ix i).k) => D y.1) (z := fun y => z y.1)
      (pb_sg hnD) (PS.sg h3) (k := fun y => y.2.val) hj
    have := PS.concat hnD P.k (f := fun i l a => TightPQRepetition.Main.packOne
      (if isFirst ((unpack (S i a)).getD 0 []) l then candOf E V (ix i) (seedOf (x i a)) (b i)
        else (unpack ((unpack (S i a)).getD 3 [])).getD l []))
      (PS.packOne (PS.ite htail.2 (PS.sg hcand) hR))
    refine this.congr fun i a => ?_
    unfold newR
    rw [pack_map_range]
    rfl
  have hkpm : PS D z (fun i a => List.replicate (kpm (ix i) (s i a)) true) :=
    count_PS hnD P.k (fun i j a => inTail ((unpack (S i a)).getD 0 []) j) htail.1
  have hfroz : PBl D z (fun i a => frozen (ix i) (s i a)) := by
    have a1 := PBl.leLen hkpm (PS.nil (D := D) (z := z))
    have a2 := PBl.leLen (PS.ones (D := D) (z := z) P.m1) h2
    refine (PBl.or a1 a2).congr fun i a => ?_
    simp [frozen, s, decSt]
  have hthrNum : PS D z (fun i a => List.replicate
      (kpm (ix i) (s i a) * m0I (ix i) * aνOf (ix i) (x i a)) true) := by
    have hm0 : PB (fun y : Σ i, Fin ((ix i).k) => z y.1) (fun y => m0I (ix y.1)) := pb_sg P.m0
    have inner : PS (fun y : Σ i, Fin ((ix i).k) => D y.1) (fun y => z y.1)
        (fun y a => List.replicate (m0I (ix y.1) * aνOf (ix y.1) (x y.1 a)) true) := by
      have := PS.concat (D := fun y : Σ i, Fin ((ix i).k) => D y.1) (z := fun y => z y.1)
        (pb_sg hnD) (T := fun y => m0I (ix y.1)) hm0
        (f := fun y _ a => List.replicate (aνOf (ix y.1) (x y.1 a)) true)
        (PS.sg (D := fun y : Σ i, Fin ((ix i).k) => D y.1) (z := fun y => z y.1)
          (T := fun y => m0I (ix y.1)) (PS.sg haνs))
      exact this.congr fun y a => (flatMap_const_replicate _ _).symm
    have := PS.concat hnD P.k (f := fun i l a => if inTail ((unpack (S i a)).getD 0 []) l
      then List.replicate (m0I (ix i) * aνOf (ix i) (x i a)) true else [])
      (PS.ite htail.1 inner PS.nil)
    refine this.congr fun i a => ?_
    rw [flatMap_replicate_if]
    simp [kpm, s, decSt, Nat.mul_assoc]
  -- the statistics of a block, for a threshold given in unary
  have hfire : ∀ (thr : ∀ i, (D i).α → Bits) (t : ∀ i, (D i).α → ℕ), PS D z thr →
      (∀ i a, (thr i a).length = t i a) →
      PBl D z (fun i a => fire E V (ix i) (aνOf (ix i) (x i a)) (aεOf (ix i) (x i a)) (s i a)
        (t i a) ((List.range (m2I (ix i))).map (recOf E V (ix i) (x i a) (b i)))) := by
    intro thr t hthr ht
    have hσ := pb_idx (z := z) P.m2
    let D' : (Σ i, Fin (m2I (ix i))) → Dom := fun y => D y.1
    let z' : (Σ i, Fin (m2I (ix i))) → ℕ := fun y => z y.1
    have hn' : PB z' (fun y => (D' y).n) := pb_sg hnD
    have hP' := ParamPB.sg E V P (fun i => m2I (ix i))
    have hf : PB z' (fun y => 3 + 2 * (b y.1 * m2I (ix y.1) + y.2.val)) :=
      PB.add (PB.const z' 3) (PB.mul (PB.const z' 2) (PB.add (pb_sg (PB.mul hb P.m2)) hσ))
    have hr : PS D' z' (fun y a => entryR (x y.1 a) (b y.1 * m2I (ix y.1) + y.2.val)) :=
      PS.item hn' (f := fun y => x y.1) (PS.sg hx) hf
    have hA : PS D' z' (fun y a => entryA (x y.1 a) (b y.1 * m2I (ix y.1) + y.2.val)) :=
      PS.item hn' (f := fun y => x y.1) (PS.sg hx) (PB.add hf (PB.const z' 1))
    have hbern : PS D' z' (fun y a =>
        bernOf E V (ix y.1) (sampleOf E V (ix y.1) (seedOf (x y.1 a)) (b y.1) y.2.val)) :=
      PS.drop (PS.take (PS.drop (D := D') (z := z') (PS.sg hseed)
        (fun y => b y.1 * bsI E V (ix y.1) + (vcI V (ix y.1) + y.2.val * slI E V (ix y.1))))
        (fun y => slI E V (ix y.1))) (fun y => (ix y.1).k * wI E V (ix y.1))
    have hreal := realB_PS (D := D') (z := z') E V hE hV hn' (fun y => ix y.1) hP'
      (mask := fun y a => (unpack (S y.1 a)).getD 0 []) (thr := fun y => thr y.1)
      (PS.sg h0) (PS.sg hthr) hr hA (fun y => s y.1) (fun _ _ => rfl) (fun y => t y.1)
      (fun y a => ht y.1 a)
      (fun y a => bernOf E V (ix y.1) (sampleOf E V (ix y.1) (seedOf (x y.1 a)) (b y.1) y.2.val))
    have href := refB_PS (D := D') (z := z') E V hE hV hn' (fun y => ix y.1) hP'
      (mask := fun y a => (unpack (S y.1 a)).getD 0 []) (thr := fun y => thr y.1)
      (aε := fun y a => List.replicate (aεOf (ix y.1) (x y.1 a)) true)
      (PS.sg h0) (PS.sg hthr) (PS.sg haεs) hbern (fun y => s y.1) (fun _ _ => rfl)
      (fun y => t y.1) (fun y a => aεOf (ix y.1) (x y.1 a)) (fun y a => ht y.1 a)
      (fun _ _ => rfl)
      (fun y a => entryR (x y.1 a) (b y.1 * m2I (ix y.1) + y.2.val))
      (fun y a => entryA (x y.1 a) (b y.1 * m2I (ix y.1) + y.2.val))
    have creal := count_PS hnD P.m2 (fun i σ a =>
      realB E V (ix i) (s i a) (t i a) (recOf E V (ix i) (x i a) (b i) σ)) hreal
    have cref := count_PS hnD P.m2 (fun i σ a =>
      refB (ix i) (s i a) (aεOf (ix i) (x i a)) (t i a) (recOf E V (ix i) (x i a) (b i) σ)) href
    refine (PBl.leLen (PS.append cref hthrNum) creal).congr fun i a => ?_
    simp only [fire, List.countP_map, List.length_append, List.length_replicate, Function.comp_def]
  have ht1 : ∀ i a, ((unpack (S i a)).getD 1 []).length = (s i a).t := fun _ _ => rfl
  have ht2 : ∀ i a, (((unpack (S i a)).getD 1 []).drop 1).length = (s i a).t - 1 := fun i a => by
    simp [s, decSt]
  have f1 := hfire _ _ h1 ht1
  have f2 := hfire _ _ (PS.drop h1 (fun _ => 1)) ht2
  have h2t : PBl D z (fun i a => decide (2 ≤ (s i a).t)) :=
    (PS.has h1 (fun _ => 1)).congr fun i a => by
      rw [decide_eq_decide]; simp [s, decSt]; omega
  have pnm := PS.packOne hnm
  have pnr := PS.packOne hnr
  have pnil : PS D z (fun _ _ => TightPQRepetition.Main.packOne []) :=
    PS.packOne PS.nil
  exact PS.ite hfroz hS (PS.ite f1
    (PS.append (PS.append (PS.append pnm (PS.packOne h1)) pnil) pnr)
    (PS.ite (PBl.and h2t f2)
      (PS.append (PS.append (PS.append pnm (PS.packOne (PS.drop h1 (fun _ => 1)))) pnil) pnr)
      (PS.append (PS.append (PS.append (PS.packOne h0) (PS.packOne h1))
        (PS.packOne (PS.append h2 (PS.single (PBl.const (fun _ => true))))))
        (PS.packOne h3))))

omit hE hV in
lemma state_PS_init (htk : ∀ i, (ix i).t ≤ (ix i).k) :
    PS (Din n) z (fun i _ => (init (ix i)).enc) := by
  have c : ∀ m : ℕ, PB z (fun _ => m) := fun m => PB.const z m
  have h1 : PS (Din n) z (fun i _ => List.replicate (ix i).k true) := PS.ones P.k
  have h2 : PS (Din n) z (fun i _ => List.replicate (ix i).t true) := by
    refine PS.const (fun i => List.replicate (ix i).t true) (M := fun i => (ix i).t) ?_
      (fun i => by simp)
    exact PB.le P.k htk
  have h3 : PS (Din n) z (fun i _ => pack (List.replicate (ix i).k [])) := by
    refine PS.const (fun i => pack (List.replicate (ix i).k [])) (M := fun i => (ix i).k * 1)
      (PB.mul P.k (c 1)) (fun i => ?_)
    refine (length_pack_le _ 0 (fun a ha => ?_)).trans (by simp)
    simp [(List.mem_replicate.1 ha).2]
  exact PS.append (PS.append (PS.append (PS.packOne h1) (PS.packOne h2))
    (PS.packOne PS.nil)) (PS.packOne h3)

/-- The state after `b` blocks. -/
lemma state_PS (htk : ∀ i, (ix i).t ≤ (ix i).k) (b : I → ℕ) (hb : PB z b)
    (hbk : ∀ i, b i ≤ kbI (ix i)) :
    PS (Din n) z (fun i a => (stateAt E V (ix i) a.1 (b i)).enc) := by
  have c : ∀ m : ℕ, PB z (fun _ => m) := fun m => PB.const z m
  have hin : PS (Din n) z (fun _ a => a.1) := PS.input hn
  let W : I → ℕ := fun i => (2 * (ix i).k + 1) + (2 * (ix i).k + 1) + (2 * kbI (ix i) + 1) +
    (2 * ((ix i).k * (2 * vcI V (ix i) + 1)) + 1)
  have hk2 : PB z (fun i => 2 * (ix i).k + 1) := PB.add (PB.mul (c 2) P.k) (c 1)
  have hW : PB z W :=
    PB.add (PB.add (PB.add hk2 hk2) (PB.add (PB.mul (c 2) P.kb) (c 1)))
      (PB.add (PB.mul (c 2) (PB.mul P.k (PB.add (PB.mul (c 2) P.vc) (c 1)))) (c 1))
  refine PS.iterate (D := Din n) hn (T := b) (W := W) hb hW
    (fun i l a => (stateAt E V (ix i) a.1 l).enc) (fun i l a S => stpS E V (ix i) a.1 l S)
    ?_ ?_ ?_ (fun i l a _ => (stpS_enc E V _ _ _).symm)
  · refine (state_PS_init E V ix n P hn htk).congr fun i a => rfl
  · intro i l a hl
    have h := stateAt_ok E V (ix i) a.1 l
    have h1 := h.mask
    have h2 := h.t
    have h3 : (stateAt E V (ix i) a.1 l).c ≤ kbI (ix i) := h.c.trans (hl.trans (hbk i))
    have h4 : (pack (stateAt E V (ix i) a.1 l).R).length ≤ (ix i).k * (2 * vcI V (ix i) + 1) := by
      refine (length_pack_le _ _ h.R).trans ?_
      rw [h.Rlen]
    have h5 : (ix i).t ≤ (ix i).k := htk i
    unfold St.enc
    simp only [List.length_append, length_packOne, List.length_replicate, W]
    omega
  · have hn' : PB (fun y : Σ i, Fin (b i) => z y.1)
        (fun y => ((Din n y.1).ext (W y.1)).n) :=
      pb_sg (PB.add hn (PB.mul (c 2) hW))
    have hx : PS (fun y : Σ i, Fin (b i) => (Din n y.1).ext (W y.1)) (fun y => z y.1)
        (fun y p => p.1.1) :=
      PS.ext (D := Din n) (z := z) hin hn (fun y : Σ i, Fin (b i) => y.1) W
    have hS : PS (fun y : Σ i, Fin (b i) => (Din n y.1).ext (W y.1)) (fun y => z y.1)
        (fun _ p => p.2.val) :=
      PS.state (fun y : Σ i, Fin (b i) => W y.1) (pb_sg hW) (fun y => Din n y.1)
    exact stp_PS (D := fun y : Σ i, Fin (b i) => (Din n y.1).ext (W y.1)) (z := fun y => z y.1)
      E V hE hV (fun y => ix y.1) (fun y => n y.1) (ParamPB.sg E V P b) (pb_sg hn) hn'
      (fun y p => p.1.1) hx hS (fun y => y.2.val) (pb_idx hb)

/-- The output of `T`. -/
lemma outF_PS (htk : ∀ i, (ix i).t ≤ (ix i).k) :
    PS (Din n) z (fun i a => outF E V (ix i) a.1) := by
  have c : ∀ m : ℕ, PB z (fun _ => m) := fun m => PB.const z m
  have h := state_PS E V hE hV ix n P hn htk (fun i => kbI (ix i)) P.kb (fun _ => le_rfl)
  have hnD : PB z (fun i => (Din n i).n) := hn
  have h0 := PS.item hnD h (k := fun _ => 0) (c 0)
  have h1 := PS.item hnD h (k := fun _ => 1) (c 1)
  have h3 := PS.item hnD h (k := fun _ => 3) (c 3)
  refine (PS.append (PS.append (PS.packOne h0) (PS.packOne h1)) h3).congr fun i a => ?_
  obtain ⟨e0, e1, _, e3⟩ := St.items (stateAt E V (ix i) a.1 (kbI (ix i)))
  rw [e0, e1, e3]
  simp [outF, pack]

/-- The next query of `T`. -/
lemma nextF_PS (htk : ∀ i, (ix i).t ≤ (ix i).k) :
    PS (Din n) z (fun i a => nextF E V (ix i) a.1) := by
  have c : ∀ m : ℕ, PB z (fun _ => m) := fun m => PB.const z m
  have hnD : PB z (fun i => (Din n i).n) := hn
  have hin : PS (Din n) z (fun _ a => a.1) := PS.input hn
  set Q : I → ℕ := fun i => qsI (ix i) with hQ
  let D' : (Σ i, Fin (Q i)) → Dom := fun y => Din n y.1
  let z' : (Σ i, Fin (Q i)) → ℕ := fun y => z y.1
  have hf : PB z' (fun y => y.2.val) := pb_idx P.qs
  have hn' : PB z' (fun y => (D' y).n) := pb_sg hnD
  have hP' := ParamPB.sg E V P Q
  have hdiv : PB z' (fun y => y.2.val / m2I (ix y.1)) :=
    PB.le hf fun y => Nat.div_le_self _ _
  have hdivk : ∀ y : Σ i, Fin (Q i), y.2.val / m2I (ix y.1) ≤ kbI (ix y.1) := by
    intro y
    have h : y.2.val < kbI (ix y.1) * m2I (ix y.1) := y.2.2
    exact le_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))
  have hmod : PB z' (fun y => y.2.val % m2I (ix y.1)) :=
    PB.le hf fun y => Nat.mod_le _ _
  have hin' : PS D' z' (fun _ a => a.1) := PS.sg (T := Q) hin
  have hst : PS D' z' (fun y a =>
      (stateAt E V (ix y.1) a.1 (y.2.val / m2I (ix y.1))).enc) :=
    state_PS E V hE hV (fun y : Σ i, Fin (Q i) => ix y.1) (fun y => n y.1) hP'
      (pb_sg hn) (fun y => htk y.1) (fun y => y.2.val / m2I (ix y.1)) hdiv hdivk
  have h0 := PS.item hn' hst (k := fun _ => 0) (PB.const z' 0)
  have h3 := PS.item hn' hst (k := fun _ => 3) (PB.const z' 3)
  have hseed : PS D' z' (fun _ a => seedOf a.1) :=
    PS.item hn' hin' (k := fun _ => 2) (PB.const z' 2)
  have hcand : PS D' z' (fun y a =>
      candOf E V (ix y.1) (seedOf a.1) (y.2.val / m2I (ix y.1))) :=
    PS.take (PS.drop hseed (fun y => y.2.val / m2I (ix y.1) * bsI E V (ix y.1)))
      (fun y => vcI V (ix y.1))
  have hchunk : PS D' z' (fun y a => chunkOf E V (ix y.1) (sampleOf E V (ix y.1) (seedOf a.1)
      (y.2.val / m2I (ix y.1)) (y.2.val % m2I (ix y.1)))) :=
    PS.take (PS.take (PS.drop hseed (fun y => y.2.val / m2I (ix y.1) * bsI E V (ix y.1) +
      (vcI V (ix y.1) + y.2.val % m2I (ix y.1) * slI E V (ix y.1))))
      (fun y => slI E V (ix y.1))) (fun y => (ix y.1).k * wI E V (ix y.1))
  have hq : PS D' z' (fun y a => queryAt E V (ix y.1) a.1 y.2.val) := by
    have hj := pb_idx (z := z') hP'.k
    have htail := inTail_PS (D := fun w : Σ y : (Σ i, Fin (Q i)), Fin (ix y.1).k => D' w.1)
      (z := fun w => z' w.1) (PS.sg (T := fun y : Σ i, Fin (Q i) => (ix y.1).k) h0)
      (j := fun w => w.2.val) hj
    have hm := PS.bit (D := fun w : Σ y : (Σ i, Fin (Q i)), Fin (ix y.1).k => D' w.1)
      (z := fun w => z' w.1) (PS.sg (T := fun y : Σ i, Fin (Q i) => (ix y.1).k) h0)
      (fun w => w.2.val)
    have hck : PS (fun w : Σ y : (Σ i, Fin (Q i)), Fin (ix y.1).k => D' w.1) (fun w => z' w.1)
        (fun w a => coordCoins (wI E V (ix w.1.1)) w.2.val (chunkOf E V (ix w.1.1)
          (sampleOf E V (ix w.1.1) (seedOf a.1) (w.1.2.val / m2I (ix w.1.1))
            (w.1.2.val % m2I (ix w.1.1))))) :=
      PS.take (PS.drop (D := fun w : Σ y : (Σ i, Fin (Q i)), Fin (ix y.1).k => D' w.1)
        (z := fun w => z' w.1) (PS.sg (T := fun y : Σ i, Fin (Q i) => (ix y.1).k) hchunk)
        (fun w => w.2.val * wI E V (ix w.1.1))) (fun w => wI E V (ix w.1.1))
    have hc' := PS.sg (T := fun y : Σ i, Fin (Q i) => (ix y.1).k) hcand
    have hR := PS.item (D := fun w : Σ y : (Σ i, Fin (Q i)), Fin (ix y.1).k => D' w.1)
      (z := fun w => z' w.1) (pb_sg hn')
      (PS.sg (T := fun y : Σ i, Fin (Q i) => (ix y.1).k) h3) (k := fun w => w.2.val) hj
    have body := PS.ite hm
      (PS.ite htail.2 (PS.append hc' (PS.drop hck (fun w => vcI V (ix w.1.1)))) hck)
      (PS.append hR (PS.drop hck (fun w => vcI V (ix w.1.1))))
    have := PS.concat hn' hP'.k (f := fun y j a =>
      if ((unpack ((stateAt E V (ix y.1) a.1 (y.2.val / m2I (ix y.1))).enc)).getD 0 []).getD j
          false then
        if isFirst ((unpack ((stateAt E V (ix y.1) a.1 (y.2.val / m2I (ix y.1))).enc)).getD 0 []) j
        then candOf E V (ix y.1) (seedOf a.1) (y.2.val / m2I (ix y.1)) ++
          (coordCoins (wI E V (ix y.1)) j (chunkOf E V (ix y.1) (sampleOf E V (ix y.1)
            (seedOf a.1) (y.2.val / m2I (ix y.1)) (y.2.val % m2I (ix y.1))))).drop (vcI V (ix y.1))
        else coordCoins (wI E V (ix y.1)) j (chunkOf E V (ix y.1) (sampleOf E V (ix y.1)
            (seedOf a.1) (y.2.val / m2I (ix y.1)) (y.2.val % m2I (ix y.1))))
      else (unpack ((unpack ((stateAt E V (ix y.1) a.1 (y.2.val / m2I (ix y.1))).enc)).getD 3
          [])).getD j [] ++
        (coordCoins (wI E V (ix y.1)) j (chunkOf E V (ix y.1) (sampleOf E V (ix y.1)
          (seedOf a.1) (y.2.val / m2I (ix y.1)) (y.2.val % m2I (ix y.1))))).drop (vcI V (ix y.1)))
      body
    refine this.congr fun y a => ?_
    obtain ⟨e0, _, _, e3⟩ :=
      St.items (stateAt E V (ix y.1) a.1 (y.2.val / m2I (ix y.1)))
    unfold queryAt qcoins
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [coordQ, e0, e3, unpack_pack]
  have hcnt : ∀ m : (Σ i, Fin (Q i)) → ℕ, PB z' m →
      PBl D' z' (fun y a => decide (m y < (unpack a.1).length)) := fun m hm =>
    PBl.hasItem hn' hin' hm
  have hg : PBl D' z' (fun y a => decide (y.2.val ≤ nEntries a.1) &&
      !decide (y.2.val + 1 ≤ nEntries a.1)) := by
    have h2 : PB z' (fun y => 2 + 2 * y.2.val) :=
      PB.add (PB.const z' 2) (PB.mul (PB.const z' 2) hf)
    have h4 : PB z' (fun y => 2 + 2 * (y.2.val + 1)) :=
      PB.add (PB.const z' 2) (PB.mul (PB.const z' 2) (PB.add hf (PB.const z' 1)))
    have a1 : PBl D' z' (fun y a => decide (y.2.val ≤ nEntries a.1)) := by
      refine (PBl.or (PBl.const (D := D') (z := z') (fun y => decide (y.2.val = 0)))
        (hcnt _ h2)).congr fun y a => ?_
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq]
      unfold nEntries
      omega
    have a2 : PBl D' z' (fun y a => decide (y.2.val + 1 ≤ nEntries a.1)) := by
      refine (hcnt _ h4).congr fun y a => ?_
      rw [decide_eq_decide]
      unfold nEntries
      omega
    exact PBl.and a1 (PBl.not a2)
  have htrue : PS D' z' (fun _ _ => [true]) := PS.single (PBl.const (fun _ => true))
  have body := PS.ite hg (PS.append htrue hq) PS.nil
  have := PS.concat hnD P.qs (f := fun i f a => if decide (f ≤ nEntries a.1) &&
    !decide (f + 1 ≤ nEntries a.1) then [true] ++ queryAt E V (ix i) a.1 f else []) body
  refine this.congr fun i a => ?_
  have key : ∀ (N e : ℕ) (G : ℕ → Bits),
      (List.range N).flatMap (fun f => if decide (f ≤ e) && !decide (f + 1 ≤ e) then G f else []) =
        if e < N then G e else [] := by
    intro N e G
    have hc : ∀ f, (decide (f ≤ e) && !decide (f + 1 ≤ e)) = decide (f = e) := by
      intro f; rw [Bool.eq_iff_iff]; simp; omega
    simp only [hc]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      rcases Nat.lt_trichotomy e N with h | rfl | h
      · have h' : N ≠ e := by omega
        simp [h, h', Nat.lt_succ_of_lt h]
      · simp
      · have h1 : ¬ e < N := by omega
        have h2 : ¬ e < N + 1 := by omega
        have h3 : N ≠ e := by omega
        simp [h1, h2, h3]
  rw [key _ _ (fun f => [true] ++ queryAt E V (ix i) a.1 f)]
  rfl

end State

/-! ## Efficiency -/

lemma pb_eventually {I : Type} {z g : I → ℕ} (h : PB z g) :
    ∃ s : ℕ → ℕ, PolyBound s ∧ ∀ i, g i ≤ s (z i) := by
  obtain ⟨c, d, k⟩ := h
  exact ⟨fun w => c * (w + 1) ^ d, polyBound_mul (polyBound_const c) (polyBound_pow
    (polyBound_add polyBound_id (polyBound_const 1)) d), k⟩

/-- Efficiency from the calculus, for an abstract preprocessor. -/
lemma efficient_of_PS (T : Preprocessor)
    (h1 : PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => T.prec i.1))
    (h2 : PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => T.seed i.1))
    (h3 : PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => T.queries i.1))
    (h4 : PS (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => Dom.str j.2)
      (fun j => j.1.1.cost + j.2) (fun j a => T.next j.1.1 a.1))
    (h5 : PS (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => Dom.str j.2)
      (fun j => j.1.1.cost + j.2) (fun j a => T.out j.1.1 a.1)) :
    T.IsEfficient := by
  obtain ⟨s1, p1, k1⟩ := pb_eventually h1
  obtain ⟨s2, p2, k2⟩ := pb_eventually h2
  obtain ⟨s3, p3, k3⟩ := pb_eventually h3
  obtain ⟨S4, hS4, k4⟩ := computed_of_PS (z := fun j : {i : PreIndex // i.t ≤ i.k} × ℕ =>
    j.1.1.cost + j.2) (n := fun j => j.2) (f := fun j x => T.next j.1.1 x) h4
  obtain ⟨S5, hS5, k5⟩ := computed_of_PS (z := fun j : {i : PreIndex // i.t ≤ i.k} × ℕ =>
    j.1.1.cost + j.2) (n := fun j => j.2) (f := fun j x => T.out j.1.1 x) h5
  obtain ⟨s4, p4, l4⟩ := pb_eventually hS4
  obtain ⟨s5, p5, l5⟩ := pb_eventually hS5
  refine ⟨fun w => s1 w + s2 w + s3 w + s4 w + s5 w,
    polyBound_add (polyBound_add (polyBound_add (polyBound_add p1 p2) p3) p4) p5, fun i hi => ?_⟩
  have a1 : T.prec i ≤ s1 i.cost := k1 ⟨i, hi⟩
  have a2 : T.seed i ≤ s2 i.cost := k2 ⟨i, hi⟩
  have a3 : T.queries i ≤ s3 i.cost := k3 ⟨i, hi⟩
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun n => ?_⟩
  have c4 : ComputedBySize (T.next i) n (S4 (⟨i, hi⟩, n)) := k4 (⟨i, hi⟩, n)
  have c5 : ComputedBySize (T.out i) n (S5 (⟨i, hi⟩, n)) := k5 (⟨i, hi⟩, n)
  have a4 : S4 (⟨i, hi⟩, n) ≤ s4 (i.cost + n) := l4 (⟨i, hi⟩, n)
  have a5 : S5 (⟨i, hi⟩, n) ≤ s5 (i.cost + n) := l5 (⟨i, hi⟩, n)
  exact ⟨computedBySize_mono c4 (by dsimp only; omega), computedBySize_mono c5 (by dsimp only; omega)⟩

attribute [local irreducible] prI seedI qsI nextF outF kbI m2I m1I m0I wI vcI slI bsI in
include hE hV in
theorem TP_efficient : (TP E V).IsEfficient := by
  have c1 : PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => i.1.lam) ∧
      PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => i.1.k) ∧
      PB (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost) (fun i => i.1.N) := by
    have h := PB.self (fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost)
    refine ⟨PB.le h fun i => ?_, PB.le h fun i => ?_, PB.le h fun i => ?_⟩ <;>
      (unfold PreIndex.cost; omega)
  have P1 := paramPB E V hE hV (z := fun i : {i : PreIndex // i.t ≤ i.k} => i.1.cost)
    (fun i => i.1) c1.1 c1.2.1 c1.2.2
  have c2 : PB (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2)
        (fun j => j.1.1.lam) ∧
      PB (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2) (fun j => j.1.1.k) ∧
      PB (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2) (fun j => j.1.1.N) ∧
      PB (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2) (fun j => j.2) := by
    have h := PB.self (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2)
    refine ⟨PB.le h fun i => ?_, PB.le h fun i => ?_, PB.le h fun i => ?_, PB.le h fun i => ?_⟩ <;>
      (simp only [PreIndex.cost]; omega)
  have P2 := paramPB E V hE hV (z := fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1.cost + j.2)
    (fun j => j.1.1) c2.1 c2.2.1 c2.2.2.1
  have hnext := nextF_PS E V hE hV (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1)
    (fun j => j.2) P2 c2.2.2.2 (fun j => j.1.2)
  have hout := outF_PS E V hE hV (fun j : {i : PreIndex // i.t ≤ i.k} × ℕ => j.1.1)
    (fun j => j.2) P2 c2.2.2.2 (fun j => j.1.2)
  exact efficient_of_PS ⟨prI, seedI E V, qsI, nextF E V, outF E V⟩ P1.pr P1.seed P1.qs hnext hout

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main

theorem chk_preprocessor_efficient (E : EncScheme) (V : Verifier) (hE : E.IsEfficient)
    (hV : V.IsEfficient) : (PreImpl.TP E V).IsEfficient :=
  Dev.L37.TP_efficient E V hE hV

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_preprocessor_efficient := @TightPQRepetition.Main.chk_preprocessor_efficient
