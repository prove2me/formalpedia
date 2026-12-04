-- Prove2me | solution 1 for TightPQRepetition.Main.claim_5_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:59:05.993527+00:00
-- url     : https://prove2.me/submissions/1df67073-5bad-455d-b6a3-707919549256

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Encryption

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

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma XorsInto.nil {n : ℕ} (t : Fin n) : XorsInto ([] : QCircuit n) t (fun _ => false) := by
  intro v
  simp [unitary_nil]

lemma XorsInto.append {n : ℕ} {c d : QCircuit n} {t : Fin n} {h k : Qubits n → Bool}
    (hc : XorsInto c t h) (hd : XorsInto d t k) (hi : Ignores h t) :
    XorsInto (c ++ d) t (fun y => xor (h y) (k y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]
  funext y
  simp only [Function.update_self, hi y, Function.update_idem]
  congr 2
  cases y t <;> cases h y <;> cases k y <;> rfl

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-- The value of an optional source wire. -/
def srcVal {n : ℕ} (s : Option (Fin n)) (y : Qubits n) : Bool :=
  match s with
  | none => false
  | some a => y a

lemma srcVal_ignores {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    Ignores (srcVal s) t := by
  intro y b
  cases s with
  | none => rfl
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    simp [srcVal, Function.update_of_ne this]

lemma exists_copy {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 1 ∧ XorsInto c t (srcVal s) := by
  cases s with
  | none => exact ⟨[], by simp, XorsInto.nil t⟩
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    exact ⟨[cxApp a t this], by simp, cxApp_xors a t this⟩

lemma exists_and {n : ℕ} (s s' : Option (Fin n)) (t : Fin n) (hs : s ≠ some t)
    (hs' : s' ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 7 ∧ XorsInto c t (fun y => srcVal s y && srcVal s' y) := by
  cases s with
  | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
  | some a =>
    cases s' with
    | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
    | some b =>
      have ha : a ≠ t := fun e => hs (by rw [e])
      have hb : b ≠ t := fun e => hs' (by rw [e])
      by_cases hab : a = b
      · subst hab
        exact ⟨[cxApp a t ha], by simp, by simpa [srcVal] using cxApp_xors a t ha⟩
      · exact ⟨toffoli a b t hab ha hb, by simp [toffoli], toffoli_xors a b t hab ha hb⟩

/-- One gate of a netlist, written into the wire `t`. `ref u` is the wire holding the value of the
earlier gate `u`, and `iw` the input wires. -/
lemma exists_gate {n nx : ℕ} (iw : Fin nx → Fin n) (ref : ℕ → Option (Fin n)) (t : Fin n)
    (hi : ∀ i, iw i ≠ t) (hr : ∀ u, ref u ≠ some t) (g : MIPRE.SAT.Gate) :
    ∃ (c : QCircuit n) (h : Qubits n → Bool), c.length ≤ 9 ∧ XorsInto c t h ∧ Ignores h t ∧
      ∀ (y : Qubits n) (x : ℕ → Bool) (vs : List Bool),
        (∀ i, x i = if hh : i < nx then y (iw ⟨i, hh⟩) else false) →
        (∀ u, vs.getD u false = srcVal (ref u) y) → h y = g.eval x vs := by
  cases g with
  | input i =>
    have hs : (if hh : i < nx then some (iw ⟨i, hh⟩) else none) ≠ some t := by
      split_ifs
      · simpa using hi _
      · simp
    obtain ⟨c, hc, hx⟩ := exists_copy _ t hs
    refine ⟨c, _, by omega, hx, srcVal_ignores _ t hs, fun y x vs hxx _ => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hxx]
    split_ifs <;> rfl
  | const b =>
    cases b
    · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | and u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    refine ⟨c, _, by omega, hx, fun y b => ?_, fun y x vs _ hv => ?_⟩
    · simp only [srcVal_ignores _ t (hr u) y b, srcVal_ignores _ t (hr v) y b]
    · simp only [MIPRE.SAT.Gate.eval, hv]
  | or u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    obtain ⟨c2, hc2, hx2⟩ := exists_copy _ t (hr v)
    have i1 := srcVal_ignores _ t (hr u)
    have i2 := srcVal_ignores _ t (hr v)
    have ia : Ignores (fun y => srcVal (ref u) y && srcVal (ref v) y) t := fun y b => by
      simp only [i1 y b, i2 y b]
    have iac : Ignores (fun y => xor (srcVal (ref u) y && srcVal (ref v) y) (srcVal (ref u) y)) t :=
      fun y b => by simp only [i1 y b, i2 y b]
    refine ⟨(c ++ c1) ++ c2, _, by simp only [List.length_append]; omega,
      (hx.append hx1 ia).append hx2 iac, fun y b => by simp only [i1 y b, i2 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> cases srcVal (ref v) y <;> rfl
  | not u =>
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    have i1 := srcVal_ignores _ t (hr u)
    refine ⟨[xApp t] ++ c1, _, by simp only [List.length_append, List.length_singleton]; omega,
      (xApp_xors t).append hx1 (fun _ _ => rfl), fun y b => by simp only [i1 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> rfl

/-- The input assignment read off the input wires. -/
def inpOf {n nx : ℕ} (iw : Fin nx → Fin n) (y : Qubits n) : ℕ → Bool :=
  fun i => if h : i < nx then y (iw ⟨i, h⟩) else false

/-- **Reversible netlist simulation.** A gate list is simulated by a circuit over `smallGates` of
size `≤ 9 · length`, writing the value of gate `k` into the fresh ancilla `aw k`. -/
theorem exists_sim {n nx : ℕ} (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  have main : ∀ m, m ≤ gs.length → ∃ c : QCircuit n, c.length ≤ 9 * m ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧
          (∀ a, (∀ k : Fin gs.length, k.val < m → aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, k.val < m →
            y' (aw k) = (vals (inpOf iw y) (gs.take m)).getD k false := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], by simp, fun y _ => ⟨y, Maps.nil y, fun _ _ => rfl, fun k hk => by omega⟩⟩
    | succ m ih =>
      intro hm
      have hml : m < gs.length := hm
      obtain ⟨c, hc, hcm⟩ := ih (by omega)
      let t := aw ⟨m, hml⟩
      let ref : ℕ → Option (Fin n) := fun u =>
        if h : u < m then some (aw ⟨u, by omega⟩) else none
      have hr : ∀ u, ref u ≠ some t := by
        intro u
        simp only [ref]
        split_ifs with h
        · intro e
          have := haw (Option.some.inj e)
          simp only [Fin.mk.injEq] at this
          omega
        · simp
      obtain ⟨d, h, hd9, hx, hig, hev⟩ := exists_gate iw ref t (fun i => hd i _) hr gs[m]
      refine ⟨c ++ d, by simp only [List.length_append]; omega, fun y hy => ?_⟩
      obtain ⟨y1, h1, h2, h3⟩ := hcm y hy
      refine ⟨_, h1.append (hx.maps hig y1), ?_, ?_⟩
      · intro a ha
        have hat : a ≠ t := fun e => ha ⟨m, hml⟩ (by simp) e.symm
        rw [Function.update_of_ne hat]
        exact h2 a (fun k hk => ha k (by omega))
      · have hlen : (vals (inpOf iw y) (gs.take m)).length = m := by
          rw [length_vals, List.length_take]; omega
        have htk : vals (inpOf iw y) (gs.take (m + 1)) =
            vals (inpOf iw y) (gs.take m) ++
              [gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m))] := by
          rw [List.take_succ_eq_append_getElem hml, vals_snoc]
        have hy1t : y1 t = false := by
          rw [h2 t (fun k hk e => by
            have := haw e
            rw [this] at hk
            simp at hk)]
          exact hy _
        have hval : h y1 = gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m)) := by
          refine hev y1 _ _ (fun i => ?_) (fun u => ?_)
          · simp only [inpOf]
            split_ifs with hi
            · exact (h2 _ (fun k _ => (hd _ k).symm)).symm
            · rfl
          · simp only [ref]
            split_ifs with hu
            · exact (h3 ⟨u, by omega⟩ hu).symm
            · rw [List.getD_eq_default _ _ (by omega)]; rfl
        intro k hk
        rw [htk]
        by_cases hkm : k.val < m
        · have hkt : aw k ≠ t := fun e => by
            have := haw e
            rw [this] at hkm
            simp at hkm
          rw [Function.update_of_ne hkt, h3 k hkm, List.getD_append _ _ _ _ (by omega)]
        · have hke : k = ⟨m, hml⟩ := Fin.ext (by simp only; omega)
          subst hke
          rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; exact le_rfl)]
          simp only [hlen, Nat.sub_self, List.getD_cons_zero]
          rw [show aw ⟨m, hml⟩ = t from rfl, Function.update_self, hy1t, hval]
          simp
  obtain ⟨c, hc, h⟩ := main gs.length le_rfl
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨y', h1, h2, h3⟩ := h y hy
  refine ⟨y', h1, fun a ha => h2 a (fun k _ => ha k), fun k => ?_⟩
  rw [h3 k k.2, List.take_length]

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

lemma flipMask_cons {n : ℕ} (t : Fin n) (w : List (Fin n)) (v : Bool) (x : Bits) (a : Fin n) :
    flipMask (t :: w) (v :: x) a = (decide (t = a) && v || flipMask w x a) := by
  simp [flipMask]

/-- XOR the values of the sources `s` (a constant or a wire) into the distinct wires `w`. -/
theorem exists_xorLoad {n : ℕ} (w : List (Fin n)) (s : List (Bool ⊕ Fin n)) (hw : w.Nodup)
    (hs : ∀ a, Sum.inr a ∈ s → a ∉ w) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨[], by simp, fun y => ?_⟩
    have : (fun a => xor (y a) (flipMask [] (s.map (Sum.elim id y)) a)) = y := by
      funext a; simp [flipMask]
    rw [this]; exact Maps.nil y
  | cons t w ih =>
    cases s with
    | nil =>
      refine ⟨[], by simp, fun y => ?_⟩
      have : (fun a => xor (y a) (flipMask (t :: w) (([] : List (Bool ⊕ Fin n)).map
          (Sum.elim id y)) a)) = y := by
        funext a; simp [flipMask]
      rw [this]; exact Maps.nil y
    | cons v s =>
      have ht : t ∉ w := (List.nodup_cons.1 hw).1
      obtain ⟨c, hc, hcm⟩ := ih s (List.nodup_cons.1 hw).2
        (fun a ha h => hs a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ h))
      have gate : ∃ (d : QCircuit n) (h : Qubits n → Bool), d.length ≤ 1 ∧ XorsInto d t h ∧
          Ignores h t ∧ ∀ y, h y = Sum.elim id y v := by
        cases v with
        | inl b =>
          cases b
          · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ => rfl⟩
          · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ => rfl⟩
        | inr a =>
          have hat : a ≠ t := fun e => hs a (by simp) (by simp [e])
          exact ⟨[cxApp a t hat], fun y => y a, by simp, cxApp_xors a t hat,
            fun y b => by simp [Function.update_of_ne hat], fun _ => rfl⟩
      obtain ⟨d, h, hd, hx, hig, hv⟩ := gate
      refine ⟨d ++ c, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
      have h1 := hx.maps hig y
      set y1 := Function.update y t (xor (y t) (h y)) with hy1
      have hsrc : s.map (Sum.elim id y1) = s.map (Sum.elim id y) := by
        refine List.map_congr_left fun q hq => ?_
        cases q with
        | inl b => rfl
        | inr a =>
          have : a ≠ t := fun e => hs a (List.mem_cons_of_mem _ hq) (by simp [e])
          simp [hy1, Function.update_of_ne this]
      have h2 := hcm y1
      rw [hsrc] at h2
      have e : (fun a => xor (y a) (flipMask (t :: w) ((v :: s).map (Sum.elim id y)) a)) =
          (fun a => xor (y1 a) (flipMask w (s.map (Sum.elim id y)) a)) := by
        funext a
        rw [List.map_cons, flipMask_cons, ← hv y]
        by_cases hat : a = t
        · subst hat
          rw [flipMask_notMem w _ a ht]
          simp [hy1]
        · simp [hy1, Function.update_of_ne hat, Ne.symm hat]
      rw [e]
      exact h1.append h2

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma lift_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ)
    (z : Qubits k) : lift e base φ (Function.extend e z base) = φ z := by
  unfold lift
  have h : ∀ a, a ∉ Set.range e → Function.extend e z base a = base a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  rw [if_pos h]
  congr 1
  funext b
  exact e.injective.extend_apply _ _ _

lemma eq_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base y : Qubits n)
    (h : ∀ a, a ∉ Set.range e → y a = base a) : Function.extend e (y ∘ e) base = y := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    exact e.injective.extend_apply _ _ _
  · rw [Function.extend_apply' _ _ _ ha, h a ha]

lemma lift_eq_sum {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    lift e base φ = ∑ z : Qubits k, φ z • Pi.single (Function.extend e z base) (1 : ℂ) := by
  funext y
  rw [Finset.sum_apply]
  by_cases h : ∀ a, a ∉ Set.range e → y a = base a
  · rw [Finset.sum_eq_single (y ∘ e)]
    · rw [Pi.smul_apply, eq_extend e base y h, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact if_pos h
    · intro z _ hz
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro e'
      apply hz
      funext b
      rw [e']
      exact (e.injective.extend_apply _ _ _).symm
    · simp
  · rw [lift, if_neg h, Finset.sum_eq_zero]
    intro z _
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro e'
    apply h
    intro a ha
    rw [e', Function.extend_apply' _ _ _ ha]

lemma embed_lift {k m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (w : Fin m ↪ Fin k)
    (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    embedOp M (w.trans e) *ᵥ lift e base φ = lift e base (embedOp M w *ᵥ φ) := by
  funext y
  rw [embedOp_mulVec]
  have key : ∀ u : Qubits m,
      lift e base φ (Function.extend (w.trans e) u y) =
        if ∀ a, a ∉ Set.range e → y a = base a then φ (Function.extend w u (y ∘ e)) else 0 := by
    intro u
    have off : ∀ a, a ∉ Set.range e → Function.extend (w.trans e) u y a = y a := by
      intro a ha
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ha ⟨w i, hi⟩)
    have on : Function.extend (w.trans e) u y ∘ e = Function.extend w u (y ∘ e) := by
      funext b
      by_cases hb : b ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hb
        rw [w.injective.extend_apply]
        exact (w.trans e).injective.extend_apply u y i
      · rw [Function.extend_apply' _ _ _ hb]
        exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩)
    unfold lift
    rw [on]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h a ha; rw [← off a ha]; exact h a ha
    · intro h a ha; rw [off a ha]; exact h a ha
  simp only [key]
  unfold lift
  split_ifs
  · rw [embedOp_mulVec]; rfl
  · simp

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma shift_lift {k n : ℕ} (c : QCircuit k) (e : Fin k ↪ Fin n) (base : Qubits n)
    (φ : Qubits k → ℂ) :
    Circuit.unitary (c.map (shiftGate e)) *ᵥ lift e base φ = lift e base (c.unitary *ᵥ φ) := by
  induction c generalizing φ with
  | nil => simp [unitary_nil]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : embedOp (shiftGate e g).gate.mat (shiftGate e g).wires *ᵥ lift e base φ =
        lift e base (embedOp g.gate.mat g.wires *ᵥ φ) := embed_lift _ _ _ _ _
    rw [this, ih]

lemma outcome_lift {k n : ℕ} (out : List (Fin k)) (r : Bits) (e : Fin k ↪ Fin n)
    (base : Qubits n) (φ : Qubits k → ℂ) :
    outcomeProj (out.map e) r *ᵥ lift e base φ = lift e base (outcomeProj out r *ᵥ φ) := by
  funext y
  unfold outcomeProj lift
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, List.map_map]
  split_ifs <;> simp

lemma norm_lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    ‖(WithLp.toLp 2 (lift e base φ) : EuclideanSpace ℂ (Qubits n))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Qubits k))‖ := by
  classical
  have key : ∑ y, ‖lift e base φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
    have hinj : Function.Injective (fun z : Qubits k => Function.extend e z base) := by
      intro a b h
      funext i
      have := congrFun h (e i)
      simpa [e.injective.extend_apply] using this
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun z : Qubits k => Function.extend e z base)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [lift_extend]
    · intro y _ hy
      have : ¬ ∀ a, a ∉ Set.range e → y a = base a := fun h =>
        hy (Finset.mem_image.2 ⟨y ∘ e, Finset.mem_univ _, eq_extend e base y h⟩)
      have h0 : lift e base φ y = 0 := if_neg this
      rw [h0]; simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt key

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-- **Precomposition.** A distinguisher `T` after a classical map computed by a netlist of size
`t`, on inputs of length `nx`, is again a distinguisher, of size `≤ 2 nx + 10 t + 2 |T|`. -/
theorem exists_precompose (T : QTest) (hs : IsState T.advice) (hnd : T.inW.Nodup)
    (F : (ℕ → Bool) → List Bool) (t : ℕ) (hF : Net F t) (nx : ℕ) :
    ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = T.out.length ∧
      T'.size ≤ 2 * nx + 10 * t + 2 * T.size ∧
      ∀ x : Bits, x.length = nx → T'.accept x = T.accept (F (inp x)) := by
  classical
  obtain ⟨gs, ps, hlen, _, hFx⟩ := hF
  set g := gs.length with hg
  let N := nx + g + T.n
  let iw : Fin nx → Fin N := fun i => ⟨i.val, by have := i.2; simp only [N]; omega⟩
  let aw : Fin gs.length → Fin N := fun k => ⟨nx + k.val, by have := k.2; simp only [N]; omega⟩
  let e : Fin T.n ↪ Fin N := ⟨fun i => ⟨nx + g + i.val, by have := i.2; simp only [N]; omega⟩,
    fun a b h => Fin.ext (by simpa using h)⟩
  have hiw : Function.Injective iw := fun a b h => Fin.ext (by simpa [iw] using h)
  have haw : Function.Injective aw := fun a b h => Fin.ext (by simpa [aw] using h)
  have hd : ∀ i k, iw i ≠ aw k := fun i k h => by
    have := congrArg Fin.val h
    simp only [iw, aw] at this
    have := i.2
    omega
  have iw_e : ∀ i, iw i ∉ Set.range e := by
    rintro i ⟨j, hj⟩
    have := congrArg Fin.val hj
    change nx + g + j.val = i.val at this
    have := i.2
    omega
  have aw_e : ∀ k, aw k ∉ Set.range e := by
    rintro k ⟨j, hj⟩
    have := congrArg Fin.val hj
    change nx + g + j.val = nx + k.val at this
    have := k.2
    omega
  obtain ⟨c1, hc1, hsim⟩ := exists_sim iw gs aw haw hd
  let w : List (Fin N) := T.inW.map e
  let srcs : List (Bool ⊕ Fin N) :=
    ps.map fun p => if h : p < gs.length then Sum.inr (aw ⟨p, h⟩) else Sum.inl false
  have hw : w.Nodup := hnd.map e.injective
  have hsrc : ∀ a, Sum.inr a ∈ srcs → a ∉ w := by
    intro a ha haw'
    obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
    split_ifs at hp with h
    obtain ⟨j, _, hj⟩ := List.mem_map.1 haw'
    exact aw_e ⟨p, h⟩ ⟨j, by rw [hj]; exact (Sum.inr.inj hp).symm⟩
  obtain ⟨c2, hc2, hload⟩ := exists_xorLoad w srcs hw hsrc
  let adv : Qubits N → ℂ := lift e (fun _ => false) (WithLp.ofLp T.advice)
  let T' : QTest :=
    { n := N
      advice := WithLp.toLp 2 adv
      inW := List.ofFn iw
      circ := (c1 ++ c2) ++ T.circ.map (shiftGate e)
      out := T.out.map e }
  refine ⟨T', ?_, List.nodup_ofFn.2 hiw, by simp [T'], ?_, fun x hx => ?_⟩
  · show ‖(WithLp.toLp 2 adv : EuclideanSpace ℂ (Qubits N))‖ = 1
    rw [norm_lift]
    exact hs
  · have hc2' : c2.length ≤ T.inW.length := by simpa [w] using hc2
    show N + (List.ofFn iw).length + ((c1 ++ c2) ++ T.circ.map (shiftGate e)).length ≤ _
    simp only [List.length_ofFn, List.length_append, List.length_map, QTest.size, Circuit.size, N]
    omega
  · let m : Qubits N := flipMask (List.ofFn iw) x
    have m_iw : ∀ i : Fin nx, m (iw i) = x.getD i false := by
      intro i
      have hi : i.val < x.length := by have := i.2; omega
      rw [Bool.eq_iff_iff]
      show flipMask (List.ofFn iw) x (iw i) = true ↔ _
      rw [flipMask_iff, List.getD_eq_getElem _ _ hi]
      constructor
      · rintro ⟨j, h1, h2⟩
        rw [List.getElem?_ofFn] at h1
        split_ifs at h1 with hj
        have : j = i.val := congrArg Fin.val (hiw (Option.some.inj h1))
        subst this
        rw [List.getElem?_eq_getElem hi] at h2
        exact Option.some.inj h2
      · intro h
        refine ⟨i.val, ?_, by rw [List.getElem?_eq_getElem hi, h]⟩
        rw [List.getElem?_ofFn, dif_pos i.2]
    have m_off : ∀ a : Fin N, (∀ i, iw i ≠ a) → m a = false := by
      intro a ha
      refine flipMask_notMem _ _ _ (fun h => ?_)
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      exact ha i hi
    -- loading the input
    have step1 : loadX (List.ofFn iw) x *ᵥ adv = lift e m (WithLp.ofLp T.advice) := by
      funext y
      rw [loadX_mulVec]
      show lift e (fun _ => false) _ (fun a => xor (y a) (m a)) = _
      unfold lift
      have me : (fun a => xor (y a) (m a)) ∘ e = y ∘ e := by
        funext j
        have : m (e j) = false := m_off _ (fun i h => iw_e i ⟨j, h.symm⟩)
        simp [this]
      rw [me]
      refine if_congr ?_ rfl rfl
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      cases h1 : y a <;> cases h2 : m a <;> simp [h1, h2]
    -- the netlist
    let S : Bits := F (inp x)
    let base1 : Qubits N := fun a =>
      if h : ∃ k, aw k = a then (vals (inp x) gs).getD h.choose.val false else m a
    have base1_aw : ∀ k, base1 (aw k) = (vals (inp x) gs).getD k.val false := by
      intro k
      have h : ∃ k', aw k' = aw k := ⟨k, rfl⟩
      simp only [base1, dif_pos h]
      rw [haw h.choose_spec]
    let σ : Qubits T.n → Qubits T.n := fun z a => xor (z a) (flipMask T.inW S a)
    have σinv : Function.Involutive σ := fun z => by funext a; simp [σ]
    have step2 : ∀ z : Qubits T.n,
        Maps (c1 ++ c2) (Function.extend e z m) (Function.extend e (σ z) base1) := by
      intro z
      set y := Function.extend e z m with hy
      have y_off : ∀ a, a ∉ Set.range e → y a = m a := fun a ha => by
        rw [hy, Function.extend_apply' _ _ _ ha]
      have yaw : ∀ k, y (aw k) = false := fun k => by
        rw [y_off _ (aw_e k)]
        exact m_off _ (fun i => hd i k)
      have yinp : inpOf iw y = inp x := by
        funext i
        unfold inpOf inp
        split_ifs with hi
        · rw [y_off _ (iw_e _), m_iw]
        · rw [List.getD_eq_default _ _ (by omega)]
      obtain ⟨y1, h1, h2, h3⟩ := hsim y yaw
      have y1_e : ∀ j, y1 (e j) = z j := by
        intro j
        rw [h2 _ (fun k h => aw_e k ⟨j, h.symm⟩), hy, e.injective.extend_apply]
      have hsv : srcs.map (Sum.elim id y1) = S := by
        simp only [S, hFx, srcs, List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp]
        split_ifs with h
        · simp only [Sum.elim_inr]
          rw [h3 ⟨p, h⟩, yinp]
        · rw [List.getD_eq_default _ _ (by rw [length_vals]; omega)]
          rfl
      have h4 := hload y1
      rw [hsv] at h4
      have final : (fun a => xor (y1 a) (flipMask w S a)) = Function.extend e (σ z) base1 := by
        funext a
        by_cases ha : a ∈ Set.range e
        · obtain ⟨j, rfl⟩ := ha
          rw [e.injective.extend_apply, y1_e]
          have : flipMask w S (e j) = flipMask T.inW S j := by
            rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
            refine exists_congr fun i => and_congr_left fun _ => ?_
            simp only [w, List.getElem?_map, Option.map_eq_some_iff]
            constructor
            · rintro ⟨b, hb, h⟩; rw [hb, e.injective h]
            · intro h; exact ⟨j, h, rfl⟩
          rw [this]
        · rw [Function.extend_apply' _ _ _ ha]
          have : flipMask w S a = false := by
            refine flipMask_notMem _ _ _ (fun h => ha ?_)
            obtain ⟨j, _, hj⟩ := List.mem_map.1 h
            exact ⟨j, hj⟩
          rw [this, Bool.xor_false]
          simp only [base1]
          split_ifs with h
          · have hk := h.choose_spec
            conv_lhs => rw [← hk]
            rw [h3, yinp]
          · rw [h2 a (fun k hk => h ⟨k, hk⟩), y_off a ha]
      rw [final] at h4
      exact h1.append h4
    have step3 : Circuit.unitary (c1 ++ c2) *ᵥ lift e m (WithLp.ofLp T.advice) =
        lift e base1 (loadX T.inW S *ᵥ WithLp.ofLp T.advice) := by
      rw [lift_eq_sum, lift_eq_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
      have : ∀ z, Circuit.unitary (c1 ++ c2) *ᵥ Pi.single (Function.extend e z m) (1 : ℂ) =
          Pi.single (Function.extend e (σ z) base1) 1 := step2
      simp only [this]
      refine Fintype.sum_equiv (Function.Involutive.toPerm σ σinv) _ _ (fun z => ?_)
      simp only [Function.Involutive.coe_toPerm]
      rw [loadX_mulVec]
      change _ = WithLp.ofLp T.advice (σ (σ z)) • _
      rw [σinv z]
    have total : (outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) *ᵥ adv =
        lift e base1 ((outcomeProj T.out [true] * T.circ.unitary * loadX T.inW S) *ᵥ
          WithLp.ofLp T.advice) := by
      show (outcomeProj (T.out.map e) [true] *
        Circuit.unitary ((c1 ++ c2) ++ T.circ.map (shiftGate e)) * loadX (List.ofFn iw) x) *ᵥ adv = _
      rw [unitary_append]
      simp only [← Matrix.mulVec_mulVec]
      rw [step1, step3, shift_lift, outcome_lift]
    show ‖act (outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) T'.advice‖ ^ 2 =
      ‖act (outcomeProj T.out [true] * T.circ.unitary * loadX T.inW S) T.advice‖ ^ 2
    congr 1
    unfold act
    show ‖(WithLp.toLp 2 ((outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) *ᵥ adv) :
      EuclideanSpace ℂ (Qubits N))‖ = _
    rw [total, norm_lift]

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

theorem net_rewire {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (l : List (Bool ⊕ ℕ)) :
    Net (fun x => l.map (Sum.elim id (fun i => (F x).getD i false))) (s + 2) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  have hv : ∀ x : ℕ → Bool, vals x (gs ++ [.const false, .const true]) =
      vals x gs ++ [false, true] := by
    intro x
    have e : gs ++ [MIPRE.SAT.Gate.const false, .const true] =
        (gs ++ [.const false]) ++ [.const true] := by simp
    rw [e, vals_snoc, vals_snoc]
    simp [MIPRE.SAT.Gate.eval]
  have hz : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD gs.length false = false := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals, Nat.sub_self]
    rfl
  have ho : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD (gs.length + 1) false = true := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]; omega), length_vals,
      Nat.add_sub_cancel_left]
    rfl
  refine ⟨gs ++ [.const false, .const true],
    l.map (Sum.elim (fun b => if b then gs.length + 1 else gs.length)
      (fun i => ps.getD i gs.length)), by simp; omega, ?_, fun x => ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases q with
    | inl b => cases b <;> simp
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i < ps.length
      · rw [List.getD_eq_getElem _ _ hi]
        have := h2 _ (List.getElem_mem hi)
        omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  · rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, hv]
    cases q with
    | inl b =>
      cases b
      · exact (hz x).symm
      · exact (ho x).symm
    | inr i =>
      simp only [Sum.elim_inr, h3 x]
      by_cases hi : i < ps.length
      · have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem hi)
        rw [List.getD_eq_getElem ps _ hi, List.getD_append _ _ _ _ hlt,
          List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      · rw [List.getD_eq_default ps _ (by omega), hz,
          List.getD_eq_default _ _ (by simpa using hi)]

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

/-- Every bit of `f a` is a constant or a fixed bit of `V a`, uniformly in `a`. -/
def Wired {α : Type} (V : α → ℕ → Bool) (f : α → Bits) : Prop :=
  ∃ l : List (Bool ⊕ ℕ), ∀ a, f a = l.map (Sum.elim id (V a))

lemma Wired.const {α : Type} (V : α → ℕ → Bool) (s : Bits) : Wired V (fun _ => s) :=
  ⟨s.map Sum.inl, fun a => by simp⟩

lemma Wired.append {α : Type} {V : α → ℕ → Bool} {f g : α → Bits} (hf : Wired V f)
    (hg : Wired V g) : Wired V (fun a => f a ++ g a) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  exact ⟨l ++ l', fun a => by simp [hl a, hl' a]⟩

lemma Wired.vars {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (L : ℕ) (idx : Fin L → ℕ)
    (h : ∀ a, f a = List.ofFn (fun i => V a (idx i))) : Wired V f :=
  ⟨List.ofFn fun i => Sum.inr (idx i), fun a => by
    rw [h a, List.map_ofFn]; rfl⟩

lemma Wired.packOne {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (hf : Wired V f) :
    Wired V (fun a => TightPQRepetition.Main.packOne (f a)) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l.flatMap (fun q => [Sum.inl true, q]) ++ [Sum.inl false], fun a => ?_⟩
  simp [TightPQRepetition.Main.packOne, hl a, List.map_flatMap, List.flatMap_map]

lemma Wired.pack {α ι : Type} {V : α → ℕ → Bool} (l : List ι) (f : ι → α → Bits)
    (hf : ∀ i ∈ l, Wired V (f i)) :
    Wired V (fun a => TightPQRepetition.Main.pack (l.map fun i => f i a)) := by
  induction l with
  | nil => exact Wired.const V []
  | cons i l ih =>
    have h := (hf i (by simp)).packOne.append (ih fun j hj => hf j (by simp [hj]))
    have e : (fun a => TightPQRepetition.Main.pack ((i :: l).map fun i => f i a)) =
        fun a => TightPQRepetition.Main.packOne (f i a) ++
          TightPQRepetition.Main.pack (l.map fun i => f i a) := by
      funext a; simp [TightPQRepetition.Main.pack]
    rw [e]; exact h

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! Claim 5.4.1: the hybrid argument. -/

namespace TightPQRepetition.Main.Dev.C541

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev

/-! ## `unpack` -/

lemma unpackAux_pairs (x rest cur : Bits) :
    unpackAux (pairs x ++ rest) cur = unpackAux rest (x.reverse ++ cur) := by
  induction x generalizing cur with
  | nil => simp [pairs]
  | cons b x ih =>
    have : pairs (b :: x) ++ rest = true :: b :: (pairs x ++ rest) := by simp [pairs]
    rw [this, unpackAux, ih]
    simp

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  unfold unpack
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : pack (a :: l) = pairs a ++ (false :: pack l) := by
      simp [pack, packOne_eq]
    rw [this, unpackAux_pairs, unpackAux, ih]
    simp

lemma pack_two (u v : Bits) : pack [u, v] = packOne u ++ packOne v := by simp [pack]

lemma length_pack_two (u v : Bits) : (pack [u, v]).length = 2 * u.length + 2 * v.length + 2 := by
  rw [pack_two, List.length_append, length_packOne, length_packOne]; omega

lemma getD_pack_fst (u v : Bits) (i : ℕ) (hi : i < u.length) :
    (pack [u, v]).getD (2 * i + 1) false = u.getD i false := by
  rw [pack_two, List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]

lemma getD_pack_snd (u v : Bits) (i : ℕ) :
    (pack [u, v]).getD (2 * u.length + 1 + (2 * i + 1)) false = v.getD i false := by
  rw [pack_two, List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne,
    Nat.add_sub_cancel_left, getD_packOne_odd]

lemma ofFn_getD (s : Bits) (L : ℕ) (h : s.length = L) :
    List.ofFn (fun i : Fin L => s.getD i false) = s := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## Averages over coins -/

lemma toBits_length {n : ℕ} (x : Qubits n) : (toBits x).length = n := by simp [toBits]

lemma avgCoins_congr (c : ℕ) {g h : Bits → ℝ} (H : ∀ r : Bits, r.length = c → g r = h r) :
    avgCoins c g = avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_congr rfl fun r _ => H (toBits r) (toBits_length r)]

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  rw [Finset.sum_const, Finset.card_univ]
  simp

lemma avgCoins_comm (a b : ℕ) (f : Bits → Bits → ℝ) :
    avgCoins a (fun u => avgCoins b (fun v => f u v)) =
      avgCoins b (fun v => avgCoins a (fun u => f u v)) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

lemma avgCoins_append (a b : ℕ) (f : Bits → ℝ) :
    avgCoins (a + b) f = avgCoins a (fun u => avgCoins b (fun v => f (u ++ v))) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add, ← Fintype.sum_prod_type']
  congr 1
  refine (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ (fun p => ?_)).symm
  simp [toBits, Fin.appendEquiv, List.ofFn_fin_append]

/-- Overwrite the bits of `r` from position `p` by `u`. -/
def splice (r : Bits) (p : ℕ) (u : Bits) : Bits := r.take p ++ (u ++ r.drop (p + u.length))

lemma avgCoins_resample (N p k : ℕ) (h : p + k ≤ N) (f : Bits → ℝ) :
    avgCoins N f = avgCoins N (fun r => avgCoins k (fun u => f (splice r p u))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ g : Bits → ℝ, avgCoins (p + k + q) g =
      avgCoins p (fun u1 => avgCoins k (fun u2 => avgCoins q (fun u3 => g (u1 ++ (u2 ++ u3))))) := by
    intro g
    rw [Nat.add_assoc, avgCoins_append]
    simp only [avgCoins_append k q]
  rw [key, key]
  refine avgCoins_congr p fun u1 h1 => ?_
  have e : avgCoins k (fun u2 => avgCoins q (fun u3 =>
        avgCoins k (fun u => f (splice (u1 ++ (u2 ++ u3)) p u)))) =
      avgCoins k (fun _ => avgCoins q (fun u3 => avgCoins k (fun u => f (u1 ++ (u ++ u3))))) := by
    refine avgCoins_congr k fun u2 h2 => ?_
    refine congrArg (avgCoins q) (funext fun u3 => ?_)
    refine avgCoins_congr k fun u hu => ?_
    have : splice (u1 ++ (u2 ++ u3)) p u = u1 ++ (u ++ u3) := by
      unfold splice
      rw [List.take_left' h1, ← List.append_assoc u1 u2, List.drop_left' (by simp [h1, h2, hu])]
    rw [this]
  rw [e, avgCoins_const, avgCoins_comm q k]

lemma exists_abs_avg_le (c : ℕ) (g h : Bits → ℝ) :
    ∃ r : Bits, r.length = c ∧ |avgCoins c g - avgCoins c h| ≤ |g r - h r| := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Qubits c))
    (fun r => |g (toBits r) - h (toBits r)|) Finset.univ_nonempty
  refine ⟨toBits r, toBits_length r, ?_⟩
  set M := |g (toBits r) - h (toBits r)|
  have h2 : (0 : ℝ) < 2 ^ c := by positivity
  unfold avgCoins
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 h2),
    inv_mul_le_iff₀ h2]
  calc _ ≤ ∑ s : Qubits c, |g (toBits s) - h (toBits s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Qubits c, M := Finset.sum_le_sum fun s _ => hr s (Finset.mem_univ s)
    _ = 2 ^ c * M := by simp

/-! ## Slices -/

def slice (r : Bits) (a n : ℕ) : Bits := (r.drop a).take n

lemma length_splice (r u : Bits) (p : ℕ) (h : p + u.length ≤ r.length) :
    (splice r p u).length = r.length := by
  simp [splice]; omega

lemma slice_splice_same (r u : Bits) (p : ℕ) (h : p + u.length ≤ r.length) :
    slice (splice r p u) p u.length = u := by
  unfold slice splice
  rw [List.drop_left' (by simp; omega), List.take_left' rfl]

lemma slice_splice_disj (r u : Bits) (p a n : ℕ) (h : p + u.length ≤ r.length)
    (hd : a + n ≤ p ∨ p + u.length ≤ a) : slice (splice r p u) a n = slice r a n := by
  have hp : (r.take p).length = p := by simp; omega
  refine List.ext_getElem? fun i => ?_
  simp only [slice, splice, List.getElem?_take, List.getElem?_drop]
  split_ifs with hi
  · rcases hd with hd | hd
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_drop, hp]
      congr 1; omega
  · rfl

lemma take_slice (r : Bits) (a n g : ℕ) (h : g ≤ n) : (slice r a n).take g = slice r a g := by
  unfold slice; rw [List.take_take, min_eq_left h]

lemma take_drop_slice (r : Bits) (a n g e : ℕ) (h : g + e ≤ n) :
    ((slice r a n).drop g).take e = slice r (a + g) e := by
  unfold slice
  rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]

lemma drop_slice (r : Bits) (a n g : ℕ) : (slice r a n).drop g = slice r (a + g) (n - g) := by
  unfold slice
  rw [List.drop_take, List.drop_drop]

/-! ## Blocks -/

section
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

lemma blocksBefore_succ (ℓ : ℕ) :
    blocksBefore E V lam (ℓ + 1) = blocksBefore E V lam ℓ + blockLen E V lam ℓ := by
  simp [blocksBefore, List.range_succ]

lemma blocksBefore_mono : Monotone (blocksBefore E V lam) :=
  monotone_nat_of_le_succ fun n => by rw [blocksBefore_succ]; omega

lemma block_le (t : ℕ) (ht : t < V.rounds lam) :
    blocksBefore E V lam t + blockLen E V lam t ≤ chainCoins E V lam := by
  rw [← blocksBefore_succ]
  exact blocksBefore_mono E V lam ht

lemma blockAt_splice_ne (r u : Bits) (p t ℓ : ℕ) (hr : r.length = chainCoins E V lam)
    (ht : t < V.rounds lam) (hp : blocksBefore E V lam t ≤ p)
    (hu : p + u.length ≤ blocksBefore E V lam t + blockLen E V lam t) (hne : ℓ ≠ t) :
    blockAt E V lam ℓ (splice r p u) = blockAt E V lam ℓ r := by
  refine slice_splice_disj r u p _ _ (by have := block_le E V lam t ht; omega) ?_
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega
  · right
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega

/-! ## The hybrids -/

/-- The secret key of round `ℓ`. -/
def skAt (r : Bits) (ℓ : ℕ) : Bits := (E.gen lam (genPart E lam (blockAt E V lam ℓ r))).2

/-- The message of round `ℓ`, with the previous secret key really encrypted or not. -/
def rmsg (head r : Bits) (ℓ : ℕ) (real : Bool) : Bits :=
  hatMessage E V lam ℓ (blockAt E V lam ℓ r) (if ℓ = 0 then head else zeros (V.qLen lam ℓ))
    (if real then skAt E V lam r (ℓ - 1) else zeros (E.skLen lam))

/-- Hybrid `j`: the previous secret key is really encrypted in the rounds `ℓ ≤ j`. -/
def hyb (j : ℕ) (head r : Bits) : Bits :=
  pack ((List.range (V.rounds lam)).map fun ℓ => rmsg E V lam head r ℓ (decide (ℓ ≤ j)))

lemma chainSample_eq (head r : Bits) :
    chainSample E V lam head r = hyb E V lam (V.rounds lam) head r := by
  unfold chainSample hyb
  congr 1
  refine List.map_congr_left fun ℓ hℓ => ?_
  have : ℓ ≤ V.rounds lam := (List.mem_range.1 hℓ).le
  simp [rmsg, this, skAt]

/-- The sample rebuilt from a challenge: round `t` is replaced by `mid`. -/
def rebuilt (t : ℕ) (mid : Bits) (other : ℕ → Bits) : Bits :=
  pack ((List.range (V.rounds lam)).map fun ℓ => if ℓ = t then mid else other ℓ)

/-- The sample for the step `t - 1 → t`, `t ≥ 1`, from the challenge `(pk, ct)`. -/
def skMid (t : ℕ) (r pk ct : Bits) : Bits :=
  pack [pk, E.enc lam pk (zeros (V.qLen lam t)) (encPart E V lam t (blockAt E V lam t r)), ct]

lemma hyb_sk (head r rg re : Bits) (j j' : ℕ) (hr : r.length = chainCoins E V lam)
    (ht : j + 1 < V.rounds lam) (hrg : rg.length = E.genCoins lam)
    (hre : re.length = E.encCoins lam (E.skLen lam)) (hj : j' = j ∨ j' = j + 1) :
    hyb E V lam j' head
        (splice (splice r (blocksBefore E V lam (j + 1)) rg)
          (blocksBefore E V lam (j + 1) + E.genCoins lam +
            E.encCoins lam (V.qLen lam (j + 1))) re) =
      rebuilt V lam (j + 1)
        (skMid E V lam (j + 1) r (E.gen lam rg).1
          (E.enc lam (E.gen lam rg).1
            (if j' = j then zeros (E.skLen lam) else skAt E V lam r j) re))
        (fun ℓ => rmsg E V lam head r ℓ (decide (ℓ ≤ j))) := by
  set t := j + 1 with htdef
  set bb := blocksBefore E V lam t with hbb
  set g := E.genCoins lam with hg
  set e := E.encCoins lam (V.qLen lam t) with he
  set es := E.encCoins lam (E.skLen lam) with hes
  have hbl : blockLen E V lam t = g + e + es := by
    simp [blockLen, htdef, hg, he, hes]
  have hle : bb + (g + e + es) ≤ chainCoins E V lam := hbl ▸ block_le E V lam t ht
  set r1 := splice r bb rg with hr1
  have l1 : r1.length = chainCoins E V lam := by
    rw [hr1, length_splice _ _ _ (by omega), hr]
  set r2 := splice r1 (bb + g + e) re with hr2
  have other : ∀ ℓ, ℓ ≠ t → blockAt E V lam ℓ r2 = blockAt E V lam ℓ r := by
    intro ℓ hℓ
    rw [hr2, blockAt_splice_ne E V lam r1 re _ t ℓ l1 ht (by omega) (by omega) hℓ, hr1,
      blockAt_splice_ne E V lam r rg _ t ℓ hr ht (by omega) (by omega) hℓ]
  have gp : genPart E lam (blockAt E V lam t r2) = rg := by
    show (slice r2 bb (blockLen E V lam t)).take g = rg
    rw [take_slice _ _ _ _ (by omega), hr2, slice_splice_disj _ _ _ _ _ (by omega)
      (Or.inl (by omega)), hr1, ← hrg]
    exact slice_splice_same _ _ _ (by omega)
  have ep : encPart E V lam t (blockAt E V lam t r2) =
      encPart E V lam t (blockAt E V lam t r) := by
    show ((slice r2 bb (blockLen E V lam t)).drop g).take e =
      ((slice r bb (blockLen E V lam t)).drop g).take e
    rw [take_drop_slice _ _ _ _ _ (by omega), take_drop_slice _ _ _ _ _ (by omega), hr2,
      slice_splice_disj _ _ _ _ _ (by omega) (Or.inl (by omega)), hr1,
      slice_splice_disj _ _ _ _ _ (by omega) (Or.inr (by omega))]
  have sp : skEncPart E V lam t (blockAt E V lam t r2) = re := by
    show (slice r2 bb (blockLen E V lam t)).drop (g + e) = re
    rw [drop_slice, show blockLen E V lam t - (g + e) = re.length by omega,
      show bb + (g + e) = bb + g + e by omega, hr2]
    exact slice_splice_same _ _ _ (by omega)
  unfold hyb rebuilt
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  by_cases hℓ : ℓ = t
  · rw [if_pos hℓ, hℓ]
    have t0 : t ≠ 0 := by omega
    unfold rmsg hatMessage skMid
    simp only [if_neg t0, gp, ep, sp]
    have hsk : skAt E V lam r2 (t - 1) = skAt E V lam r j := by
      have : t - 1 = j := by omega
      rw [this]; unfold skAt; rw [other j (by omega)]
    rw [hsk]
    rcases hj with h | h
    · have : decide (t ≤ j') = false := decide_eq_false (by omega)
      rw [this, if_pos h]; simp
    · have : decide (t ≤ j') = true := decide_eq_true (by omega)
      rw [this, if_neg (by omega : j' ≠ j)]; simp
  · rw [if_neg hℓ]
    have hd : decide (ℓ ≤ j') = decide (ℓ ≤ j) := by
      rw [decide_eq_decide]; omega
    unfold rmsg
    rw [hd, other ℓ hℓ]
    by_cases h : ℓ ≤ j
    · have : skAt E V lam r2 (ℓ - 1) = skAt E V lam r (ℓ - 1) := by
        unfold skAt; rw [other (ℓ - 1) (by omega)]
      rw [this]
    · simp [h]

lemma hyb_head (head head' r rg re : Bits) (hr : r.length = chainCoins E V lam)
    (ht : 0 < V.rounds lam) (hrg : rg.length = E.genCoins lam)
    (hre : re.length = E.encCoins lam (V.qLen lam 0)) :
    hyb E V lam 0 head (splice (splice r 0 rg) (E.genCoins lam) re) =
      rebuilt V lam 0
        (pack [(E.gen lam rg).1, E.enc lam (E.gen lam rg).1 head re, []])
        (fun ℓ => rmsg E V lam head' r ℓ false) := by
  set g := E.genCoins lam with hg
  set e := E.encCoins lam (V.qLen lam 0) with he
  have hbb : blocksBefore E V lam 0 = 0 := rfl
  have hbl : blockLen E V lam 0 = g + e := by simp [blockLen, hg, he]
  have hle : g + e ≤ chainCoins E V lam := by
    have := block_le E V lam 0 ht
    omega
  set r1 := splice r 0 rg with hr1
  have l1 : r1.length = chainCoins E V lam := by
    rw [hr1, length_splice _ _ _ (by omega), hr]
  set r2 := splice r1 g re with hr2
  have other : ∀ ℓ, ℓ ≠ 0 → blockAt E V lam ℓ r2 = blockAt E V lam ℓ r := by
    intro ℓ hℓ
    rw [hr2, blockAt_splice_ne E V lam r1 re _ 0 ℓ l1 ht (by omega) (by omega) hℓ, hr1,
      blockAt_splice_ne E V lam r rg _ 0 ℓ hr ht (by omega) (by omega) hℓ]
  have gp : genPart E lam (blockAt E V lam 0 r2) = rg := by
    show (slice r2 0 (blockLen E V lam 0)).take g = rg
    rw [take_slice _ _ _ _ (by omega), hr2, slice_splice_disj _ _ _ _ _ (by omega)
      (Or.inl (by omega)), hr1, ← hrg]
    exact slice_splice_same _ _ _ (by omega)
  have ep : encPart E V lam 0 (blockAt E V lam 0 r2) = re := by
    show ((slice r2 0 (blockLen E V lam 0)).drop g).take e = re
    rw [take_drop_slice _ _ _ _ _ (by omega), Nat.zero_add, hr2, ← hre]
    exact slice_splice_same _ _ _ (by omega)
  unfold hyb rebuilt
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  by_cases hℓ : ℓ = 0
  · rw [if_pos hℓ, hℓ]
    unfold rmsg hatMessage
    simp only [if_true, gp, ep]
  · rw [if_neg hℓ]
    have hd : decide (ℓ ≤ 0) = false := decide_eq_false (by omega)
    unfold rmsg
    rw [hd, other ℓ hℓ]
    simp [hℓ]

end

/-! ## The reduction test -/

/-- Challenge inputs of the right lengths. -/
abbrev Chal (P C : ℕ) := {a : Bits × Bits // a.1.length = P ∧ a.2.length = C}

/-- Given a test `T`, build a test on the challenge `pack [pk, ct]` that rebuilds a sample whose
round `t` consists of `pk`, `ct` and possibly a further encryption under `pk`. -/
lemma exists_test (T : QTest) (hs : IsState T.advice) (hnd : T.inW.Nodup)
    (E : EncScheme) (V : Verifier) (lam P C q S : ℕ) (coins : Bits)
    (hlen : ∀ pk : Bits, (E.enc lam pk (zeros q) coins).length = E.ctLen lam q)
    (henc : ComputedBySize (fun y => E.enc lam ((unpack y).getD 0 []) ((unpack y).getD 1 [])
      ((unpack y).getD 2 [])) (2 * P + 2 * q + 2 * coins.length + 3) S)
    (t : ℕ) (other : ℕ → Bits) (mid : Bits → Bits → List Bits)
    (hmid : mid = (fun pk ct => [pk, E.enc lam pk (zeros q) coins, ct]) ∨
      mid = (fun pk ct => [pk, ct, []])) :
    ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = T.out.length ∧
      T'.size ≤ 2 * (2 * P + 2 * C + 2) + 10 * (2 * (2 * P + 2 * C + 2) + 4 + S * (S + 1)) +
        2 * T.size ∧
      ∀ pk ct : Bits, pk.length = P → ct.length = C →
        T'.accept (pack [pk, ct]) =
          T.accept (rebuilt V lam t (pack (mid pk ct)) other) := by
  set nx := 2 * P + 2 * C + 2 with hnx
  let X : Chal P C → Bits := fun a => pack [a.1.1, a.1.2]
  have hX : ∀ a, (X a).length = nx := fun a => by
    simp only [X, length_pack_two, a.2.1, a.2.2, hnx]
  -- the input of the encryption circuit
  let V0 : Chal P C → ℕ → Bool := fun a i =>
    (List.ofFn (fun i : Fin nx => inp (X a) i)).getD i false
  have hV0 : ∀ a i, V0 a i = (X a).getD i false := by
    intro a i
    show (List.ofFn (fun i : Fin nx => (X a).getD i false)).getD i false = _
    rw [ofFn_getD _ _ (hX a)]
  have wpk0 : Wired V0 (fun a => a.1.1) := by
    refine Wired.vars P (fun i => 2 * i.val + 1) (fun a => ?_)
    have : (fun i : Fin P => V0 a (2 * i.val + 1)) = fun i : Fin P => a.1.1.getD i false := by
      funext i
      rw [hV0]
      exact getD_pack_fst _ _ _ (by rw [a.2.1]; exact i.2)
    rw [this, ofFn_getD _ _ a.2.1]
  have wg : Wired V0 (fun a => pack [a.1.1, zeros q, coins]) := by
    have := Wired.pack (V := V0) [(0 : ℕ), 1, 2]
      (fun i a => if i = 0 then a.1.1 else if i = 1 then zeros q else coins) (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · simpa using wpk0
        · simpa using Wired.const V0 (zeros q)
        · simpa using Wired.const V0 coins)
    simpa using this
  obtain ⟨lg, hlg⟩ := wg
  have netG := net_rewire (net_inputs nx) lg
  obtain ⟨F2, netF2, hF2⟩ := net_of_computedBySize henc
  have net0 := Net.append (net_inputs nx) (Net.comp netG netF2)
  set W : (ℕ → Bool) → List Bool := fun x =>
    List.ofFn (fun i : Fin nx => x i) ++
      F2 (fun i => (lg.map (Sum.elim id
        (fun k => (List.ofFn (fun i : Fin nx => x i)).getD k false))).getD i false) with hW
  let Vw : Chal P C → ℕ → Bool := fun a i => (W (inp (X a))).getD i false
  have hVw1 : ∀ a i, i < nx → Vw a i = (X a).getD i false := by
    intro a i hi
    show (W (inp (X a))).getD i false = _
    rw [hW]
    dsimp only
    rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hi)]
    exact hV0 a i
  have hVw2 : ∀ a i, i < E.ctLen lam q →
      Vw a (nx + (2 * i + 1)) = (E.enc lam a.1.1 (zeros q) coins).getD i false := by
    intro a i _
    show (W (inp (X a))).getD _ false = _
    rw [hW]
    dsimp only
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
      Nat.add_sub_cancel_left]
    have e1 : lg.map (Sum.elim id
        (fun k => (List.ofFn (fun i : Fin nx => inp (X a) i)).getD k false)) =
        pack [a.1.1, zeros q, coins] := (hlg a).symm
    rw [e1]
    have l1 : (pack [a.1.1, zeros q, coins]).length =
        2 * P + 2 * q + 2 * coins.length + 3 := by
      simp [pack, length_packOne, a.2.1, zeros]; omega
    have h := (hF2 _ l1).2 (2 * i + 1)
    refine h.trans ?_
    rw [getD_packOne_odd, unpack_pack]
    rfl
  have wpk : Wired Vw (fun a => a.1.1) := by
    refine Wired.vars P (fun i => 2 * i.val + 1) (fun a => ?_)
    have : (fun i : Fin P => Vw a (2 * i.val + 1)) = fun i : Fin P => a.1.1.getD i false := by
      funext i
      have := i.2
      rw [hVw1 _ _ (by omega)]
      exact getD_pack_fst _ _ _ (by rw [a.2.1]; exact i.2)
    rw [this, ofFn_getD _ _ a.2.1]
  have wct : Wired Vw (fun a => a.1.2) := by
    refine Wired.vars C (fun i => 2 * P + 1 + (2 * i.val + 1)) (fun a => ?_)
    have : (fun i : Fin C => Vw a (2 * P + 1 + (2 * i.val + 1))) =
        fun i : Fin C => a.1.2.getD i false := by
      funext i
      have := i.2
      rw [hVw1 _ _ (by omega)]
      have h := getD_pack_snd a.1.1 a.1.2 i.val
      rwa [a.2.1] at h
    rw [this, ofFn_getD _ _ a.2.2]
  have wc : Wired Vw (fun a => E.enc lam a.1.1 (zeros q) coins) := by
    refine Wired.vars (E.ctLen lam q) (fun i => nx + (2 * i.val + 1)) (fun a => ?_)
    have : (fun i : Fin (E.ctLen lam q) => Vw a (nx + (2 * i.val + 1))) =
        fun i : Fin (E.ctLen lam q) => (E.enc lam a.1.1 (zeros q) coins).getD i false := by
      funext i
      exact hVw2 a i.val i.2
    rw [this, ofFn_getD _ _ (hlen _)]
  have wmid : Wired Vw (fun a => pack (mid a.1.1 a.1.2)) := by
    rcases hmid with h | h <;> subst h
    · have := Wired.pack (V := Vw) [(0 : ℕ), 1, 2]
        (fun i a => if i = 0 then a.1.1 else if i = 1 then E.enc lam a.1.1 (zeros q) coins
          else a.1.2) (fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl
          · simpa using wpk
          · simpa using wc
          · simpa using wct)
      simpa using this
    · have := Wired.pack (V := Vw) [(0 : ℕ), 1, 2]
        (fun i a => if i = 0 then a.1.1 else if i = 1 then a.1.2 else []) (fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl
          · simpa using wpk
          · simpa using wct
          · simpa using Wired.const Vw [])
      simpa using this
  have wR : Wired Vw (fun a => rebuilt V lam t (pack (mid a.1.1 a.1.2)) other) := by
    refine Wired.pack (V := Vw) (List.range (V.rounds lam))
      (fun ℓ a => if ℓ = t then pack (mid a.1.1 a.1.2) else other ℓ) (fun ℓ _ => ?_)
    by_cases h : ℓ = t
    · simpa [h] using wmid
    · simpa [h] using Wired.const Vw (other ℓ)
  obtain ⟨lR, hlR⟩ := wR
  have netR := net_rewire net0 lR
  obtain ⟨T', h1, h2, h3, h4, h5⟩ := exists_precompose T hs hnd _ _ netR nx
  refine ⟨T', h1, h2, h3, ?_, fun pk ct hpk hct => ?_⟩
  · refine h4.trans ?_
    have : nx + (nx + 2 + S * (S + 1)) + 2 = 2 * nx + 4 + S * (S + 1) := by omega
    rw [this]
  · let a : Chal P C := ⟨(pk, ct), hpk, hct⟩
    rw [h5 (pack [pk, ct]) (hX a)]
    exact congrArg T.accept (hlR a).symm

/-! ## Negligibility -/

lemma negligible_mul (δ f : ℕ → ℝ) (hδ : Negligible δ) (hf0 : ∀ n, 0 ≤ f n) (P : Polynomial ℕ)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n * δ n)
    (hf : ∀ n, f n ≤ ((P.eval n : ℕ) : ℝ)) : Negligible g := by
  obtain ⟨k, K, hK⟩ : ∃ k K : ℕ, ∀ n : ℕ, P.eval n ≤ K * (n + 1) ^ k := by
    refine ⟨P.natDegree, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have : i ≤ P.natDegree := by
      have := Finset.mem_range.1 hi; omega
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) this)
  refine ⟨hg0, fun c => ?_⟩
  obtain ⟨N, hN⟩ := hδ.2 (c + k + 1)
  refine ⟨max N (K + 1), fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfK : f n ≤ (K : ℝ) * ((n : ℝ) + 1) ^ k := by
    refine (hf n).trans ?_
    exact_mod_cast hK n
  have hKx : (K : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : K < n + 1)
  calc g n ≤ f n * δ n := hg n
    _ ≤ ((K : ℝ) * ((n : ℝ) + 1) ^ k) * (1 / ((n : ℝ) + 1) ^ (c + k + 1)) :=
        mul_le_mul hfK h1.le (hδ.1 n) (by positivity)
    _ = (K : ℝ) / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ c) := by
        rw [pow_succ, pow_add]
        field_simp
    _ < 1 * (1 / ((n : ℝ) + 1) ^ c) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one x0]; exact hKx
    _ = _ := one_mul _

/-! ## The claim -/

theorem main (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient) (q₁ : ℕ → Bits)
    (hq : ∀ lam, (q₁ lam).length = V.qLen lam 0) :
    CompIndist (chainCoins E V) (chainCoins E V)
      (fun lam => chainSample E V lam (zeros (V.qLen lam 0)))
      (fun lam => chainSample E V lam (q₁ lam)) := by
  intro T hT
  obtain ⟨hTv, ⟨PT, hPT⟩⟩ := hT
  obtain ⟨⟨Ppk, hpk⟩, ⟨Psk, hsk⟩, ⟨Pg, hgc⟩, ⟨sE, ⟨Q, hQ⟩, hct⟩, hgen, henclen, _, hEenc, _⟩ := hE
  obtain ⟨⟨Pm, hm⟩, _, ⟨sV, ⟨PV, hPV⟩, hqlen⟩, _, _, _⟩ := hV
  obtain ⟨sc, ⟨Q3, hQ3⟩, hcomp⟩ := hEenc
  set P1 : Polynomial ℕ := Ppk + Psk + Pg + PV with hP1
  set P2 : Polynomial ℕ := Q.comp (Polynomial.X + P1) with hP2
  set Bx : Polynomial ℕ := 2 * P1 + 2 * P2 + 2 with hBx
  set Bn : Polynomial ℕ := 4 * P1 + 2 * P2 + 3 with hBn
  set Sp : Polynomial ℕ := Q3.comp (Polynomial.X + Bn) with hSp
  set bnd : Polynomial ℕ := 2 * Bx + 10 * (2 * Bx + 4 + Sp * (Sp + 1)) + 2 * PT with hbnd
  -- elementary bounds
  have b1 : ∀ lam, E.pkLen lam ≤ P1.eval lam ∧ E.skLen lam ≤ P1.eval lam ∧
      E.genCoins lam ≤ P1.eval lam := by
    intro lam
    have := hpk lam
    have := hsk lam
    have := hgc lam
    simp only [hP1, Polynomial.eval_add]
    omega
  have bq : ∀ lam j, j < V.rounds lam → V.qLen lam j ≤ P1.eval lam := by
    intro lam j hj
    have := (hqlen lam j hj).trans (hPV lam)
    simp only [hP1, Polynomial.eval_add]
    omega
  have b2 : ∀ lam L, L ≤ P1.eval lam →
      E.encCoins lam L ≤ P2.eval lam ∧ E.ctLen lam L ≤ P2.eval lam := by
    intro lam L hL
    have h : sE (lam + L) ≤ P2.eval lam := by
      refine (hQ _).trans ?_
      simp only [hP2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact eval_mono Q (by omega)
    exact ⟨(hct lam L).1.trans h, (hct lam L).2.trans h⟩
  -- the hybrid values
  let z : ℕ → Bits := fun lam => zeros (V.qLen lam 0)
  let A : ℕ → ℕ → Bits → ℝ := fun lam j head =>
    avgCoins (chainCoins E V lam) fun r => (T lam).accept (hyb E V lam j head r)
  let hd : ℕ → Bool → Bits := fun lam b => if b then q₁ lam else z lam
  let gap : (lam : ℕ) → Option (Bool × Fin (V.rounds lam)) → ℝ := fun lam i =>
    match i with
    | none => |A lam 0 (z lam) - A lam 0 (q₁ lam)|
    | some (b, j) => |A lam (j.val + 1) (hd lam b) - A lam j.val (hd lam b)|
  -- the reduction for one step
  have red : ∀ lam i, ∃ (T' : QTest) (m0 m1 : Bits),
      IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
      m0.length = m1.length ∧ m0.length ≤ P1.eval lam ∧
      gap lam i ≤ |E.challengeAccept T' lam m0 - E.challengeAccept T' lam m1| := by
    intro lam i
    have triv : gap lam i = 0 → ∃ (T' : QTest) (m0 m1 : Bits),
        IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
        m0.length = m1.length ∧ m0.length ≤ P1.eval lam ∧
        gap lam i ≤ |E.challengeAccept T' lam m0 - E.challengeAccept T' lam m1| := by
      intro h
      refine ⟨T lam, [], [], (hTv lam).1, (hTv lam).2.1, (hTv lam).2.2, ?_, rfl, by simp,
        by rw [h]; exact abs_nonneg _⟩
      have : (T lam).size ≤ PT.eval lam := hPT lam
      simp only [hbnd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    -- the test, for the challenge ciphertext of a message of length `L`
    have test : ∀ (L t : ℕ), L ≤ P1.eval lam → t < V.rounds lam →
        ∀ (coins : Bits), coins.length ≤ P2.eval lam → ∀ (other : ℕ → Bits)
          (mid : Bits → Bits → List Bits),
          (mid = (fun pk ct => [pk, E.enc lam pk (zeros (V.qLen lam t)) coins, ct]) ∨
            mid = (fun pk ct => [pk, ct, []])) →
          ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧
            T'.size ≤ bnd.eval lam ∧
            ∀ pk ct : Bits, pk.length = E.pkLen lam → ct.length = E.ctLen lam L →
              T'.accept (pack [pk, ct]) =
                (T lam).accept (rebuilt V lam t (pack (mid pk ct)) other) := by
      intro L t hL ht coins hcoins other mid hmid
      set n' := 2 * E.pkLen lam + 2 * V.qLen lam t + 2 * coins.length + 3 with hn'
      have hn : n' ≤ Bn.eval lam := by
        have := (b1 lam).1
        have := bq lam t ht
        simp only [hBn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega
      have hS : sc (lam + n') ≤ Sp.eval lam := by
        refine (hQ3 _).trans ?_
        simp only [hSp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact eval_mono Q3 (by omega)
      have henc := computedBySize_mono (hcomp lam n') hS
      obtain ⟨T', h1, h2, h3, h4, h5⟩ := exists_test (T lam) (hTv lam).1 (hTv lam).2.1 E V lam
        (E.pkLen lam) (E.ctLen lam L) (V.qLen lam t) (Sp.eval lam) coins
        (fun pk => by rw [henclen]; simp [zeros]) henc t other mid hmid
      refine ⟨T', h1, h2, h3.trans (hTv lam).2.2, h4.trans ?_, h5⟩
      have hx : 2 * E.pkLen lam + 2 * E.ctLen lam L + 2 ≤ Bx.eval lam := by
        have := (b1 lam).1
        have := (b2 lam L hL).2
        simp only [hBx, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega
      have : (T lam).size ≤ PT.eval lam := hPT lam
      simp only [hbnd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    have pklen : ∀ rg, (E.gen lam rg).1.length = E.pkLen lam := fun rg => (hgen lam rg).1
    cases i with
    | none =>
      by_cases hm0 : V.rounds lam = 0
      · refine triv ?_
        have : ∀ h, hyb E V lam 0 h = fun _ => pack [] := fun h => by
          funext r; simp [hyb, hm0]
        simp only [gap, A, this, sub_self, abs_zero]
      have ht : 0 < V.rounds lam := Nat.pos_of_ne_zero hm0
      set L := V.qLen lam 0 with hLdef
      have hL : L ≤ P1.eval lam := bq lam 0 ht
      let other : Bits → ℕ → Bits := fun r ℓ => rmsg E V lam [] r ℓ false
      let mid : Bits → Bits → List Bits := fun pk ct => [pk, ct, []]
      have T'ex := fun r => test L 0 hL ht [] (by simp) (other r) mid (Or.inr rfl)
      choose T' h1 h2 h3 h4 h5 using T'ex
      have hA : ∀ h : Bits, h.length = L → A lam 0 h =
          avgCoins (chainCoins E V lam) (fun r => E.challengeAccept (T' r) lam h) := by
        intro h hh
        have hbl : E.genCoins lam + E.encCoins lam L ≤ chainCoins E V lam := by
          have := block_le E V lam 0 ht
          simpa [blockLen, blocksBefore, ← hLdef] using this
        simp only [A]
        rw [avgCoins_resample (chainCoins E V lam) (E.genCoins lam) (E.encCoins lam L) hbl,
          avgCoins_resample (chainCoins E V lam) 0 (E.genCoins lam) (by omega)]
        refine avgCoins_congr _ fun r hr => ?_
        unfold EncScheme.challengeAccept
        rw [hh]
        refine avgCoins_congr _ fun rg hrg => ?_
        refine avgCoins_congr _ fun re hre => ?_
        rw [h5 r _ _ (pklen rg) (by rw [henclen, hh]),
          hyb_head E V lam h [] r rg re hr ht hrg hre]
      have hz : (z lam).length = L := by simp [z, zeros, hLdef]
      have hq' : (q₁ lam).length = L := hq lam
      obtain ⟨r, _, hr⟩ := exists_abs_avg_le (chainCoins E V lam)
        (fun r => E.challengeAccept (T' r) lam (z lam))
        (fun r => E.challengeAccept (T' r) lam (q₁ lam))
      refine ⟨T' r, z lam, q₁ lam, h1 r, h2 r, h3 r, h4 r, by rw [hz, hq'], by omega, ?_⟩
      simp only [gap]
      rw [hA _ hz, hA _ hq']
      exact hr
    | some p =>
      obtain ⟨b, j⟩ := p
      by_cases hj : j.val + 1 < V.rounds lam
      swap
      · refine triv ?_
        have : hyb E V lam (j.val + 1) (hd lam b) = hyb E V lam j.val (hd lam b) := by
          funext r
          unfold hyb
          congr 1
          refine List.map_congr_left fun ℓ hℓ => ?_
          have := List.mem_range.1 hℓ
          have e : decide (ℓ ≤ j.val + 1) = decide (ℓ ≤ j.val) := by
            rw [decide_eq_decide]; omega
          rw [e]
        simp only [gap, A, this, sub_self, abs_zero]
      set t := j.val + 1 with htdef
      set L := E.skLen lam with hLdef
      have hL : L ≤ P1.eval lam := (b1 lam).2.1
      let other : Bits → ℕ → Bits := fun r ℓ =>
        rmsg E V lam (hd lam b) r ℓ (decide (ℓ ≤ j.val))
      let coins : Bits → Bits := fun r => encPart E V lam t (blockAt E V lam t r)
      let mid : Bits → Bits → Bits → List Bits := fun r pk ct =>
        [pk, E.enc lam pk (zeros (V.qLen lam t)) (coins r), ct]
      have hcoins : ∀ r, (coins r).length ≤ P2.eval lam := fun r => by
        refine le_trans ?_ (b2 lam _ (bq lam t hj)).1
        simp only [coins, encPart, List.length_take]
        exact min_le_left _ _
      have T'ex := fun r => test L t hL hj (coins r) (hcoins r) (other r) (mid r) (Or.inl rfl)
      choose T' h1 h2 h3 h4 h5 using T'ex
      let msg : Bits → ℕ → Bits := fun r j' => if j' = j.val then zeros L else skAt E V lam r j.val
      have msglen : ∀ r j', (msg r j').length = L := by
        intro r j'
        simp only [msg]
        split_ifs
        · simp [zeros]
        · exact (hgen lam _).2
      have hA : ∀ j', (j' = j.val ∨ j' = t) → A lam j' (hd lam b) =
          avgCoins (chainCoins E V lam) (fun r => E.challengeAccept (T' r) lam (msg r j')) := by
        intro j' hj'
        have hbl : blocksBefore E V lam t + E.genCoins lam + E.encCoins lam (V.qLen lam t) +
            E.encCoins lam L ≤ chainCoins E V lam := by
          have := block_le E V lam t hj
          have e : blockLen E V lam t = E.genCoins lam + E.encCoins lam (V.qLen lam t) +
              E.encCoins lam L := by simp [blockLen, htdef, hLdef]
          omega
        simp only [A]
        rw [avgCoins_resample (chainCoins E V lam)
            (blocksBefore E V lam t + E.genCoins lam + E.encCoins lam (V.qLen lam t))
            (E.encCoins lam L) hbl,
          avgCoins_resample (chainCoins E V lam) (blocksBefore E V lam t) (E.genCoins lam)
            (by omega)]
        refine avgCoins_congr _ fun r hr => ?_
        unfold EncScheme.challengeAccept
        rw [msglen]
        refine avgCoins_congr _ fun rg hrg => ?_
        refine avgCoins_congr _ fun re hre => ?_
        rw [h5 r _ _ (pklen rg) (by rw [henclen, msglen]),
          hyb_sk E V lam (hd lam b) r rg re j.val j' hr hj hrg hre hj']
        rfl
      obtain ⟨r, _, hr⟩ := exists_abs_avg_le (chainCoins E V lam)
        (fun r => E.challengeAccept (T' r) lam (msg r t))
        (fun r => E.challengeAccept (T' r) lam (msg r j.val))
      refine ⟨T' r, msg r t, msg r j.val, h1 r, h2 r, h3 r, h4 r, by rw [msglen, msglen],
        by rw [msglen]; exact hL, ?_⟩
      simp only [gap]
      rw [← htdef, hA t (Or.inr rfl), hA j.val (Or.inl rfl)]
      exact hr
  -- choose the worst step for each security parameter
  have worst : ∀ lam, ∃ i, ∀ i', gap lam i' ≤ gap lam i := fun lam => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Option (Bool × Fin (V.rounds lam)))) (gap lam) Finset.univ_nonempty
    exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩
  choose iw hiw using worst
  have red' := fun lam => red lam (iw lam)
  choose T' m0 m1 c1 c2 c3 c4 c5 c6 c7 using red'
  have hneg := hsec T' ⟨fun lam => ⟨c1 lam, c2 lam, c3 lam⟩, bnd, c4⟩ m0 m1 c5 ⟨P1, c6⟩
  refine negligible_mul _ (fun lam => 2 * (V.rounds lam : ℝ) + 1) hneg
    (fun _ => by positivity) (2 * Pm + 1) _ (fun _ => abs_nonneg _) (fun lam => ?_) (fun lam => ?_)
  · set δ := |E.challengeAccept (T' lam) lam (m0 lam) - E.challengeAccept (T' lam) lam (m1 lam)|
      with hδ
    have hgap : ∀ i, gap lam i ≤ δ := fun i => (hiw lam i).trans (c7 lam)
    have e0 : ∀ h, avgCoins (chainCoins E V lam)
        (fun r => (T lam).accept (chainSample E V lam h r)) = A lam (V.rounds lam) h := by
      intro h
      simp only [A, chainSample_eq]
    have tele : ∀ b, |A lam (V.rounds lam) (hd lam b) - A lam 0 (hd lam b)| ≤
        (V.rounds lam : ℝ) * δ := by
      intro b
      rw [← Finset.sum_range_sub (fun j => A lam j (hd lam b))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ δ fun j hj => ?_).trans (by simp)
      exact hgap (some (b, ⟨j, Finset.mem_range.1 hj⟩))
    have t0 : |A lam (V.rounds lam) (z lam) - A lam 0 (z lam)| ≤ (V.rounds lam : ℝ) * δ :=
      tele false
    have t1 : |A lam (V.rounds lam) (q₁ lam) - A lam 0 (q₁ lam)| ≤ (V.rounds lam : ℝ) * δ :=
      tele true
    have th : |A lam 0 (z lam) - A lam 0 (q₁ lam)| ≤ δ := hgap none
    show |avgCoins (chainCoins E V lam) (fun r => (T lam).accept (chainSample E V lam (z lam) r)) -
      avgCoins (chainCoins E V lam) (fun r => (T lam).accept (chainSample E V lam (q₁ lam) r))| ≤
      (2 * (V.rounds lam : ℝ) + 1) * δ
    rw [e0, e0]
    rw [abs_le] at t0 t1 th ⊢
    constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, th.1, th.2]
  · have : V.rounds lam ≤ Pm.eval lam := hm lam
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    push_cast
    have : (V.rounds lam : ℝ) ≤ ((Pm.eval lam : ℕ) : ℝ) := by exact_mod_cast this
    linarith

end TightPQRepetition.Main.Dev.C541

namespace TightPQRepetition.Main

/-- Claim 5.4.1 (printed p. 24, PDF p. 26). -/
theorem chk_claim_5_4_1 (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient) (q₁ : ℕ → Bits)
    (hq : ∀ lam, (q₁ lam).length = V.qLen lam 0) :
    CompIndist (chainCoins E V) (chainCoins E V)
      (fun lam => chainSample E V lam (zeros (V.qLen lam 0)))
      (fun lam => chainSample E V lam (q₁ lam)) :=
  Dev.C541.main E hE hsec V hV q₁ hq

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_claim_5_4_1 := @TightPQRepetition.Main.chk_claim_5_4_1
