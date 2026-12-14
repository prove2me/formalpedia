-- Prove2me | solution 1 for SubspaceConv.transposition
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:16:08.736786+00:00
-- url     : https://prove2.me/submissions/f97f3af0-e0aa-4565-9276-9b1395e7e078

import Mathlib
import Definitions.hex_14.hex_f4.Def_SubspaceConv_LinSLP

universe u

open SubspaceConv

namespace P2M_c940300b

open SubspaceConv

/-! ### Evaluation lemmas -/

section Eval

variable {ι : Type*} {A : Type*} [CommRing A]

theorem evalGates_append (pinv : A) (inp : ι → A) (xs ys : List (Gate ι)) (vals : List A) :
    LinSLP.evalGates pinv inp (xs ++ ys) vals =
      LinSLP.evalGates pinv inp ys (LinSLP.evalGates pinv inp xs vals) := by
  induction xs generalizing vals with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem evalGates_cons (pinv : A) (inp : ι → A) (x : Gate ι) (xs : List (Gate ι))
    (vals : List A) :
    LinSLP.evalGates pinv inp (x :: xs) vals =
      LinSLP.evalGates pinv inp xs (vals ++ [x.value pinv inp vals]) := rfl

theorem evalGates_nil (pinv : A) (inp : ι → A) (vals : List A) :
    LinSLP.evalGates pinv inp [] vals = vals := rfl

theorem evalGates_prefix (pinv : A) (inp : ι → A) (gs : List (Gate ι)) (vals : List A) :
    ∃ l, LinSLP.evalGates pinv inp gs vals = vals ++ l := by
  induction gs generalizing vals with
  | nil => exact ⟨[], by rw [evalGates_nil, List.append_nil]⟩
  | cons x xs ih =>
    obtain ⟨l, hl⟩ := ih (vals ++ [x.value pinv inp vals])
    refine ⟨x.value pinv inp vals :: l, ?_⟩
    rw [evalGates_cons, hl, List.append_assoc, List.singleton_append]

theorem evalGates_length (pinv : A) (inp : ι → A) (gs : List (Gate ι)) (vals : List A) :
    (LinSLP.evalGates pinv inp gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => rw [evalGates_nil, List.length_nil, Nat.add_zero]
  | cons x xs ih =>
    rw [evalGates_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem getD_evalGates_of_lt (pinv : A) (inp : ι → A) (gs : List (Gate ι)) (vals : List A)
    {r : ℕ} (h : r < vals.length) :
    (LinSLP.evalGates pinv inp gs vals).getD r 0 = vals.getD r 0 := by
  obtain ⟨l, hl⟩ := evalGates_prefix pinv inp gs vals
  rw [hl, List.getD_append _ _ _ _ h]

theorem value_congr (pinv : A) (inp : ι → A) (G : Gate ι) (j : ℕ) (hG : G.RefsBelow j)
    (V w : List A) (h : ∀ a < j, V.getD a 0 = w.getD a 0) :
    G.value pinv inp V = G.value pinv inp w := by
  cases G with
  | input i => rfl
  | zero => rfl
  | add a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [Gate.value, h a hG.1, h b hG.2]
  | sub a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [Gate.value, h a hG.1, h b hG.2]
  | zmul z a =>
    simp only [Gate.RefsBelow] at hG
    simp only [Gate.value, h a hG]
  | invp a =>
    simp only [Gate.RefsBelow] at hG
    simp only [Gate.value, h a hG]

/-- The value of register `j` of a well-formed program is the value of gate `j` evaluated on
all registers. -/
theorem eval_gate {κ : Type*} (P : LinSLP ι κ) (hP : P.WellFormed) (pinv : A) (f : ι → A)
    (j : ℕ) (hj : j < P.gates.length) :
    (LinSLP.evalGates pinv f P.gates []).getD j 0 =
      (P.gates[j]).value pinv f (LinSLP.evalGates pinv f P.gates []) := by
  have hV : (LinSLP.evalGates pinv f (P.gates.take j) []).length = j := by
    rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hw : LinSLP.evalGates pinv f P.gates [] =
      LinSLP.evalGates pinv f (P.gates.drop (j + 1))
        (LinSLP.evalGates pinv f (P.gates.take j) [] ++
          [(P.gates[j]).value pinv f (LinSLP.evalGates pinv f (P.gates.take j) [])]) := by
    calc LinSLP.evalGates pinv f P.gates []
        = LinSLP.evalGates pinv f (P.gates.take j ++ P.gates.drop j) [] := by
          rw [List.take_append_drop]
      _ = LinSLP.evalGates pinv f (P.gates.drop j)
            (LinSLP.evalGates pinv f (P.gates.take j) []) := evalGates_append _ _ _ _ _
      _ = LinSLP.evalGates pinv f (P.gates[j] :: P.gates.drop (j + 1))
            (LinSLP.evalGates pinv f (P.gates.take j) []) := by
          rw [← List.drop_eq_getElem_cons hj]
      _ = _ := evalGates_cons _ _ _ _ _
  have hlt1 : j < (LinSLP.evalGates pinv f (P.gates.take j) [] ++
      [(P.gates[j]).value pinv f (LinSLP.evalGates pinv f (P.gates.take j) [])]).length := by
    rw [List.length_append, hV, List.length_singleton]
    omega
  have h1 : (LinSLP.evalGates pinv f P.gates []).getD j 0 =
      (P.gates[j]).value pinv f (LinSLP.evalGates pinv f (P.gates.take j) []) := by
    rw [hw, getD_evalGates_of_lt pinv f _ _ hlt1,
      List.getD_append_right _ _ 0 j (le_of_eq hV)]
    simp [hV]
  have h2 : ∀ a < j, (LinSLP.evalGates pinv f (P.gates.take j) []).getD a 0 =
      (LinSLP.evalGates pinv f P.gates []).getD a 0 := by
    intro a ha
    have hlt2 : a < (LinSLP.evalGates pinv f (P.gates.take j) [] ++
        [(P.gates[j]).value pinv f (LinSLP.evalGates pinv f (P.gates.take j) [])]).length := by
      rw [List.length_append, hV, List.length_singleton]
      omega
    rw [hw, getD_evalGates_of_lt pinv f _ _ hlt2,
      List.getD_append _ _ 0 a (by rw [hV]; exact ha)]
  rw [h1]
  exact value_congr pinv f _ j (hP.1 j hj) _ _ h2

end Eval

/-! ### The construction -/

/-- State of the backward pass: the gates of the transposed program built so far, and for each
register of `P` (`Sum.inl k`) and each input of `P` (`Sum.inr i`) the register of the transposed
program holding its accumulator (`0` is a `zero` register, meaning an empty accumulator). -/
structure St (ι κ : Type*) where
  gs : List (Gate κ)
  acc : ℕ ⊕ ι → ℕ

theorem sum_split' {α M : Type*} [DecidableEq α] [AddCommMonoid M] (s : Finset α)
    (F G : α → M) {X : α} (hX : X ∈ s) (h : ∀ x ∈ s, x ≠ X → F x = G x) :
    (∑ x ∈ s, F x) + G X = (∑ x ∈ s, G x) + F X := by
  rw [← Finset.add_sum_erase s F hX, ← Finset.add_sum_erase s G hX,
    Finset.sum_congr rfl (fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))]
  abel

theorem sum_split {α M : Type*} [DecidableEq α] [AddCommGroup M] (s : Finset α)
    (F G : α → M) {X : α} (hX : X ∈ s) (h : ∀ x ∈ s, x ≠ X → F x = G x) :
    ∑ x ∈ s, F x = ∑ x ∈ s, G x - G X + F X := by
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
  exact sum_split' s F G hX h

theorem wf_append {κ : Type*} {l : List (Gate κ)} (hl : ∀ t (h : t < l.length), (l[t]).RefsBelow t)
    (x : Gate κ) (hx : x.RefsBelow l.length) :
    ∀ t (h : t < (l ++ [x]).length), ((l ++ [x])[t]).RefsBelow t := by
  intro t ht
  rw [List.length_append, List.length_singleton] at ht
  by_cases h : t < l.length
  · rw [List.getElem_append_left h]
    exact hl t h
  · have ht' : t = l.length := by omega
    subst ht'
    rw [List.getElem_append_right (le_refl _)]
    simpa using hx

section Construction

variable {ι κ : Type*} [DecidableEq ι]

def push (S : St ι κ) (x : Gate κ) : St ι κ := ⟨S.gs ++ [x], S.acc⟩

def setAcc (S : St ι κ) (X : ℕ ⊕ ι) (v : ℕ) : St ι κ := ⟨S.gs, Function.update S.acc X v⟩

theorem acc_setAcc (S : St ι κ) (X : ℕ ⊕ ι) (v : ℕ) (y : ℕ ⊕ ι) :
    (setAcc S X v).acc y = Function.update S.acc X v y := rfl

theorem gs_setAcc (S : St ι κ) (X : ℕ ⊕ ι) (v : ℕ) : (setAcc S X v).gs = S.gs := rfl

theorem gs_push (S : St ι κ) (x : Gate κ) : (push S x).gs = S.gs ++ [x] := rfl

theorem acc_push (S : St ι κ) (x : Gate κ) : (push S x).acc = S.acc := rfl

/-- Add register `c` into the accumulator `X` (aliasing when the accumulator is empty). -/
def addTo (S : St ι κ) (X : ℕ ⊕ ι) (c : ℕ) : St ι κ :=
  if c = 0 then S
  else if S.acc X = 0 then setAcc S X c
  else setAcc (push S (Gate.add (S.acc X) c)) X S.gs.length

/-- Subtract register `c` from the accumulator `X`. -/
def subFrom (S : St ι κ) (X : ℕ ⊕ ι) (c : ℕ) : St ι κ :=
  setAcc (push S (Gate.sub (S.acc X) c)) X S.gs.length

/-- Process (backwards) gate `G` sitting at register `j`. -/
def stepG (j : ℕ) (S : St ι κ) : Gate ι → St ι κ
  | Gate.input i => addTo (setAcc S (Sum.inl j) 0) (Sum.inr i) (S.acc (Sum.inl j))
  | Gate.zero => setAcc S (Sum.inl j) 0
  | Gate.add a b => addTo (addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j)))
      (Sum.inl b) (S.acc (Sum.inl j))
  | Gate.sub a b => subFrom (addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j)))
      (Sum.inl b) (S.acc (Sum.inl j))
  | Gate.zmul z a => addTo (push (setAcc S (Sum.inl j) 0) (Gate.zmul z (S.acc (Sum.inl j))))
      (Sum.inl a) S.gs.length
  | Gate.invp a => addTo (push (setAcc S (Sum.inl j) 0) (Gate.invp (S.acc (Sum.inl j))))
      (Sum.inl a) S.gs.length

def step (P : LinSLP ι κ) (j : ℕ) (S : St ι κ) : St ι κ := stepG j S (P.gates.getD j Gate.zero)

/-- Process the gates `t-1, t-2, …, 0`. -/
def back (P : LinSLP ι κ) : ℕ → St ι κ → St ι κ
  | 0, S => S
  | t + 1, S => back P t (step P t S)

/-- Read the new input `o` and add it to the accumulator of its output wire. -/
def initStep (P : LinSLP ι κ) (S : St ι κ) (o : κ) : St ι κ :=
  addTo (push S (Gate.input o)) (Sum.inl (P.out o)) S.gs.length

def start : St ι κ := ⟨[Gate.zero], fun _ => 0⟩

/-- Invariant: register `0` is a `zero` gate, accumulators are registers, gates are well formed. -/
def InvS (S : St ι κ) : Prop :=
  (∃ rest, S.gs = Gate.zero :: rest) ∧ (∀ x, S.acc x < S.gs.length) ∧
    ∀ t (h : t < S.gs.length), (S.gs[t]).RefsBelow t

/-- `S'` extends the gate list of `S`. -/
def Ext (S S' : St ι κ) : Prop := ∃ ys, S'.gs = S.gs ++ ys

theorem ext_refl (S : St ι κ) : Ext S S := ⟨[], (List.append_nil _).symm⟩

theorem ext_trans {S₁ S₂ S₃ : St ι κ} (h₁ : Ext S₁ S₂) (h₂ : Ext S₂ S₃) : Ext S₁ S₃ := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  exact ⟨y₁ ++ y₂, by rw [hy₂, hy₁, List.append_assoc]⟩

theorem ext_push (S : St ι κ) (x : Gate κ) : Ext S (push S x) := ⟨[x], rfl⟩

theorem ext_setAcc (S : St ι κ) (X : ℕ ⊕ ι) (v : ℕ) : Ext S (setAcc S X v) :=
  ⟨[], (List.append_nil _).symm⟩

theorem ext_addTo (S : St ι κ) (X : ℕ ⊕ ι) (c : ℕ) : Ext S (addTo S X c) := by
  unfold addTo
  split_ifs
  · exact ext_refl S
  · exact ext_setAcc S X c
  · exact ext_trans (ext_push S _) (ext_setAcc _ X _)

theorem ext_subFrom (S : St ι κ) (X : ℕ ⊕ ι) (c : ℕ) : Ext S (subFrom S X c) :=
  ext_trans (ext_push S _) (ext_setAcc _ X _)

theorem Ext.length_le {S S' : St ι κ} (h : Ext S S') : S.gs.length ≤ S'.gs.length := by
  obtain ⟨ys, hys⟩ := h
  rw [hys, List.length_append]
  omega

theorem inv_push {S : St ι κ} (hS : InvS S) (x : Gate κ) (hx : x.RefsBelow S.gs.length) :
    InvS (push S x) := by
  obtain ⟨⟨rest, hrest⟩, hacc, hwf⟩ := hS
  refine ⟨⟨rest ++ [x], ?_⟩, fun y => ?_, wf_append hwf x hx⟩
  · rw [gs_push, hrest, List.cons_append]
  · have := hacc y
    rw [acc_push, gs_push, List.length_append, List.length_singleton]
    omega

theorem inv_setAcc {S : St ι κ} (hS : InvS S) (X : ℕ ⊕ ι) {v : ℕ} (hv : v < S.gs.length) :
    InvS (setAcc S X v) := by
  obtain ⟨h0, hacc, hwf⟩ := hS
  refine ⟨h0, fun y => ?_, hwf⟩
  rw [acc_setAcc, gs_setAcc, Function.update_apply]
  split_ifs
  · exact hv
  · exact hacc y

theorem inv_addTo {S : St ι κ} (hS : InvS S) (X : ℕ ⊕ ι) {c : ℕ} (hc : c < S.gs.length) :
    InvS (addTo S X c) := by
  unfold addTo
  split_ifs
  · exact hS
  · exact inv_setAcc hS X hc
  · refine inv_setAcc (inv_push hS (Gate.add (S.acc X) c) ⟨hS.2.1 X, hc⟩) X ?_
    rw [gs_push, List.length_append, List.length_singleton]
    omega

theorem inv_subFrom {S : St ι κ} (hS : InvS S) (X : ℕ ⊕ ι) {c : ℕ} (hc : c < S.gs.length) :
    InvS (subFrom S X c) := by
  refine inv_setAcc (inv_push hS (Gate.sub (S.acc X) c) ⟨hS.2.1 X, hc⟩) X ?_
  rw [gs_push, List.length_append, List.length_singleton]
  omega

theorem acc_addTo_ne (S : St ι κ) {X Y : ℕ ⊕ ι} (c : ℕ) (h : Y ≠ X) :
    (addTo S X c).acc Y = S.acc Y := by
  unfold addTo
  split_ifs
  · rfl
  · rw [acc_setAcc, Function.update_of_ne h]
  · rw [acc_setAcc, Function.update_of_ne h, acc_push]

theorem acc_subFrom_ne (S : St ι κ) {X Y : ℕ ⊕ ι} (c : ℕ) (h : Y ≠ X) :
    (subFrom S X c).acc Y = S.acc Y := by
  unfold subFrom
  rw [acc_setAcc, Function.update_of_ne h, acc_push]

end Construction

/-! ### Semantics of the state -/

/-- The accumulator domain: registers `< N` of `P` and all inputs of `P`. -/
def D (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ℕ ⊕ ι) := (Finset.range N).disjSum Finset.univ

theorem inl_mem_D {ι : Type*} [Fintype ι] {N k : ℕ} (h : k < N) : (Sum.inl k : ℕ ⊕ ι) ∈ D ι N := by
  simp [D, h]

theorem inr_mem_D {ι : Type*} [Fintype ι] {N : ℕ} (i : ι) : (Sum.inr i : ℕ ⊕ ι) ∈ D ι N := by
  simp [D]

section Sem

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] {A : Type*} [CommRing A]

/-- Register values of the transposed program built so far. -/
def E (pinv : A) (g : κ → A) (S : St ι κ) : List A := LinSLP.evalGates pinv g S.gs []

def val (pinv : A) (g : κ → A) (S : St ι κ) (r : ℕ) : A := (E pinv g S).getD r 0

/-- The bilinear quantity preserved by the backward pass. -/
def L (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) (S : St ι κ) : A :=
  ∑ x ∈ D ι N, val pinv g S (S.acc x) * W x

theorem val_setAcc (pinv : A) (g : κ → A) (S : St ι κ) (X : ℕ ⊕ ι) (v r : ℕ) :
    val pinv g (setAcc S X v) r = val pinv g S r := rfl

theorem E_length (pinv : A) (g : κ → A) (S : St ι κ) : (E pinv g S).length = S.gs.length := by
  unfold E
  rw [evalGates_length, List.length_nil, Nat.zero_add]

theorem Ext.val_eq {S S' : St ι κ} (h : Ext S S') (pinv : A) (g : κ → A) {r : ℕ}
    (hr : r < S.gs.length) : val pinv g S' r = val pinv g S r := by
  obtain ⟨ys, hys⟩ := h
  have hr' : r < (E pinv g S).length := by rw [E_length]; exact hr
  unfold val
  have hE : E pinv g S' = LinSLP.evalGates pinv g ys (E pinv g S) := by
    unfold E
    rw [hys, evalGates_append]
  rw [hE]
  exact getD_evalGates_of_lt pinv g ys (E pinv g S) hr'

theorem val_zero {S : St ι κ} (hS : InvS S) (pinv : A) (g : κ → A) : val pinv g S 0 = 0 := by
  obtain ⟨rest, hrest⟩ := hS.1
  have hE : E pinv g S = LinSLP.evalGates pinv g rest ([] ++ [(Gate.zero : Gate κ).value pinv g []]) := by
    unfold E
    rw [hrest, evalGates_cons]
  have h0 : 0 < ([] ++ [(Gate.zero : Gate κ).value pinv g []]).length := by simp
  unfold val
  rw [hE, getD_evalGates_of_lt pinv g rest _ h0]
  simp [Gate.value]

theorem val_push_len (pinv : A) (g : κ → A) (S : St ι κ) (x : Gate κ) :
    val pinv g (push S x) S.gs.length = x.value pinv g (E pinv g S) := by
  have h : E pinv g (push S x) = E pinv g S ++ [x.value pinv g (E pinv g S)] := by
    unfold E
    rw [gs_push, evalGates_append, evalGates_cons, evalGates_nil]
  unfold val
  rw [h, List.getD_append_right _ _ 0 S.gs.length (le_of_eq (E_length pinv g S))]
  simp [E_length]

theorem L_setAcc (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) (S : St ι κ) {X : ℕ ⊕ ι}
    (hX : X ∈ D ι N) (v : ℕ) :
    L N W pinv g (setAcc S X v) =
      L N W pinv g S - val pinv g S (S.acc X) * W X + val pinv g S v * W X := by
  unfold L
  rw [sum_split (D ι N) (fun x => val pinv g (setAcc S X v) ((setAcc S X v).acc x) * W x)
    (fun x => val pinv g S (S.acc x) * W x) hX
    (fun x _ hne => by simp only [val_setAcc, acc_setAcc, Function.update_of_ne hne])]
  simp only [val_setAcc, acc_setAcc, Function.update_self]

theorem L_push (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) {S : St ι κ}
    (hacc : ∀ x, S.acc x < S.gs.length) (x : Gate κ) :
    L N W pinv g (push S x) = L N W pinv g S := by
  unfold L
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [acc_push, (ext_push S x).val_eq pinv g (hacc y)]

theorem L_addTo (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) {S : St ι κ} (hS : InvS S)
    {X : ℕ ⊕ ι} (hX : X ∈ D ι N) {c : ℕ} (hc : c < S.gs.length) :
    L N W pinv g (addTo S X c) = L N W pinv g S + val pinv g S c * W X := by
  unfold addTo
  split_ifs with h0 h1
  · rw [h0, val_zero hS]
    ring
  · rw [L_setAcc N W pinv g S hX c, h1, val_zero hS]
    ring
  · rw [L_setAcc N W pinv g _ hX, L_push N W pinv g hS.2.1, acc_push,
      (ext_push S _).val_eq pinv g (hS.2.1 X), val_push_len]
    simp only [Gate.value]
    have e2 : (E pinv g S).getD (S.acc X) 0 = val pinv g S (S.acc X) := rfl
    have e3 : (E pinv g S).getD c 0 = val pinv g S c := rfl
    rw [e2, e3]
    ring

theorem L_subFrom (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) {S : St ι κ} (hS : InvS S)
    {X : ℕ ⊕ ι} (hX : X ∈ D ι N) (c : ℕ) :
    L N W pinv g (subFrom S X c) = L N W pinv g S - val pinv g S c * W X := by
  unfold subFrom
  rw [L_setAcc N W pinv g _ hX, L_push N W pinv g hS.2.1, acc_push,
    (ext_push S _).val_eq pinv g (hS.2.1 X), val_push_len]
  simp only [Gate.value]
  have e2 : (E pinv g S).getD (S.acc X) 0 = val pinv g S (S.acc X) := rfl
  have e3 : (E pinv g S).getD c 0 = val pinv g S c := rfl
  rw [e2, e3]
  ring

end Sem

/-! ### Cost accounting -/

def ind (r : ℕ) : ℕ := if r = 0 then 0 else 1

theorem ind_le_one (r : ℕ) : ind r ≤ 1 := by
  unfold ind
  split_ifs <;> omega

theorem ind_zero : ind 0 = 0 := by simp [ind]

theorem ind_of_ne {r : ℕ} (h : r ≠ 0) : ind r = 1 := by simp [ind, h]

/-- Weight of a gate: `1` for arithmetic operations, `0` for inputs and zeros. -/
def opw {ι : Type*} : Gate ι → ℕ
  | Gate.input _ => 0
  | Gate.zero => 0
  | Gate.add _ _ => 1
  | Gate.sub _ _ => 1
  | Gate.zmul _ _ => 1
  | Gate.invp _ => 1

theorem opw_eq {ι : Type*} (G : Gate ι) : opw G = if G.IsOp then 1 else 0 := by
  cases G <;> rfl

section Cost

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

/-- Potential: the number of nonempty accumulators. -/
def Φ (N : ℕ) (S : St ι κ) : ℕ := ∑ x ∈ D ι N, ind (S.acc x)

def cst (S : St ι κ) : ℕ := S.gs.countP Gate.IsOp

theorem Φ_setAcc (N : ℕ) (S : St ι κ) {X : ℕ ⊕ ι} (hX : X ∈ D ι N) (v : ℕ) :
    Φ N (setAcc S X v) + ind (S.acc X) = Φ N S + ind v := by
  unfold Φ
  rw [sum_split' (D ι N) (fun x => ind ((setAcc S X v).acc x)) (fun x => ind (S.acc x)) hX
    (fun x _ hne => by simp only [acc_setAcc, Function.update_of_ne hne])]
  simp only [acc_setAcc, Function.update_self]

theorem Φ_push (N : ℕ) (S : St ι κ) (x : Gate κ) : Φ N (push S x) = Φ N S := rfl

theorem cst_push_op (S : St ι κ) (x : Gate κ) (hx : x.IsOp = true) :
    cst (push S x) = cst S + 1 := by
  unfold cst
  rw [gs_push, List.countP_append, List.countP_singleton, if_pos hx]

theorem cst_push_nop (S : St ι κ) (x : Gate κ) (hx : x.IsOp = false) :
    cst (push S x) = cst S := by
  have hx' : ¬ (x.IsOp = true) := by rw [hx]; decide
  unfold cst
  rw [gs_push, List.countP_append, List.countP_singleton, if_neg hx', Nat.add_zero]

theorem cst_setAcc (S : St ι κ) (X : ℕ ⊕ ι) (v : ℕ) : cst (setAcc S X v) = cst S := rfl

theorem costΦ_addTo (N : ℕ) (S : St ι κ) {X : ℕ ⊕ ι} (hX : X ∈ D ι N) (c : ℕ) :
    cst (addTo S X c) + Φ N (addTo S X c) ≤ cst S + Φ N S + ind c := by
  unfold addTo
  split_ifs with h0 h1
  · omega
  · have h := Φ_setAcc N S hX c
    rw [h1, ind_zero] at h
    rw [cst_setAcc]
    omega
  · have h := Φ_setAcc N (push S (Gate.add (S.acc X) c)) hX S.gs.length
    rw [acc_push, Φ_push, ind_of_ne h1] at h
    rw [cst_setAcc, cst_push_op S (Gate.add (S.acc X) c) rfl, ind_of_ne h0]
    have hl := ind_le_one S.gs.length
    omega

theorem costΦ_subFrom (N : ℕ) (S : St ι κ) {X : ℕ ⊕ ι} (hX : X ∈ D ι N) (c : ℕ) :
    cst (subFrom S X c) + Φ N (subFrom S X c) ≤ cst S + Φ N S + 2 := by
  unfold subFrom
  have h := Φ_setAcc N (push S (Gate.sub (S.acc X) c)) hX S.gs.length
  rw [acc_push, Φ_push] at h
  rw [cst_setAcc, cst_push_op S (Gate.sub (S.acc X) c) rfl]
  have hl := ind_le_one S.gs.length
  omega

end Cost

/-! ### One backward step -/

section Step

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

theorem InvS.pos {S : St ι κ} (hS : InvS S) : 0 < S.gs.length := by
  obtain ⟨rest, hrest⟩ := hS.1
  rw [hrest, List.length_cons]
  omega

theorem inv_stepG {S : St ι κ} (hS : InvS S) (j : ℕ) (G : Gate ι) : InvS (stepG j S G) := by
  have hS0 : InvS (setAcc S (Sum.inl j) 0) := inv_setAcc hS _ hS.pos
  have hc0 : S.acc (Sum.inl j) < (setAcc S (Sum.inl j) 0).gs.length := hS.2.1 _
  cases G with
  | input i =>
    simp only [stepG]
    exact inv_addTo hS0 (Sum.inr i) hc0
  | zero =>
    simp only [stepG]
    exact hS0
  | add a b =>
    simp only [stepG]
    have h1 := inv_addTo hS0 (Sum.inl a) hc0
    exact inv_addTo h1 (Sum.inl b)
      (lt_of_lt_of_le hc0 (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) _).length_le)
  | sub a b =>
    simp only [stepG]
    have h1 := inv_addTo hS0 (Sum.inl a) hc0
    exact inv_subFrom h1 (Sum.inl b)
      (lt_of_lt_of_le hc0 (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) _).length_le)
  | zmul z a =>
    simp only [stepG]
    have h1 := inv_push hS0 (Gate.zmul z (S.acc (Sum.inl j))) hc0
    have hlen : S.gs.length < (push (setAcc S (Sum.inl j) 0)
        (Gate.zmul z (S.acc (Sum.inl j)))).gs.length := by
      rw [gs_push, gs_setAcc, List.length_append, List.length_singleton]
      omega
    exact inv_addTo h1 (Sum.inl a) hlen
  | invp a =>
    simp only [stepG]
    have h1 := inv_push hS0 (Gate.invp (S.acc (Sum.inl j))) hc0
    have hlen : S.gs.length < (push (setAcc S (Sum.inl j) 0)
        (Gate.invp (S.acc (Sum.inl j)))).gs.length := by
      rw [gs_push, gs_setAcc, List.length_append, List.length_singleton]
      omega
    exact inv_addTo h1 (Sum.inl a) hlen

theorem L_stepG {A : Type*} [CommRing A] (N : ℕ) (pinv : A) (g : κ → A) (f : ι → A)
    (w : List A) {S : St ι κ} (hS : InvS S) {j : ℕ} (hj : j < N) (G : Gate ι)
    (hG : G.RefsBelow j) (hw : w.getD j 0 = G.value pinv f w) :
    L N (Sum.elim (fun k => w.getD k 0) f) pinv g (stepG j S G) =
      L N (Sum.elim (fun k => w.getD k 0) f) pinv g S := by
  have hS0 : InvS (setAcc S (Sum.inl j) 0) := inv_setAcc hS _ hS.pos
  have hc0 : S.acc (Sum.inl j) < (setAcc S (Sum.inl j) 0).gs.length := hS.2.1 _
  have hL0 := L_setAcc N (Sum.elim (fun k => w.getD k 0) f) pinv g S (inl_mem_D hj) 0
  rw [val_zero hS] at hL0
  cases G with
  | input i =>
    simp only [stepG]
    rw [L_addTo N _ pinv g hS0 (inr_mem_D i) hc0, hL0, val_setAcc]
    simp only [Gate.value] at hw
    simp only [Sum.elim_inl, Sum.elim_inr, hw]
    ring
  | zero =>
    simp only [stepG]
    rw [hL0]
    simp only [Gate.value] at hw
    simp only [Sum.elim_inl, hw]
    ring
  | add a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    have hS1 := inv_addTo hS0 (Sum.inl a) hc0
    have hc1 := lt_of_lt_of_le hc0 (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a)
      (S.acc (Sum.inl j))).length_le
    rw [L_addTo N _ pinv g hS1 (inl_mem_D (hG.2.trans hj)) hc1,
      L_addTo N _ pinv g hS0 (inl_mem_D (hG.1.trans hj)) hc0, hL0,
      (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j))).val_eq pinv g hc0,
      val_setAcc]
    simp only [Gate.value] at hw
    simp only [Sum.elim_inl, hw]
    ring
  | sub a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    have hS1 := inv_addTo hS0 (Sum.inl a) hc0
    have hc1 := lt_of_lt_of_le hc0 (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a)
      (S.acc (Sum.inl j))).length_le
    rw [L_subFrom N _ pinv g hS1 (inl_mem_D (hG.2.trans hj)),
      L_addTo N _ pinv g hS0 (inl_mem_D (hG.1.trans hj)) hc0, hL0,
      (ext_addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j))).val_eq pinv g hc0,
      val_setAcc]
    simp only [Gate.value] at hw
    simp only [Sum.elim_inl, hw]
    ring
  | zmul z a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    have hS1 := inv_push hS0 (Gate.zmul z (S.acc (Sum.inl j))) hc0
    have hlen : S.gs.length < (push (setAcc S (Sum.inl j) 0)
        (Gate.zmul z (S.acc (Sum.inl j)))).gs.length := by
      rw [gs_push, gs_setAcc, List.length_append, List.length_singleton]
      omega
    rw [L_addTo N _ pinv g hS1 (inl_mem_D (hG.trans hj)) hlen, L_push N _ pinv g hS0.2.1, hL0]
    have hv := val_push_len pinv g (setAcc S (Sum.inl j) 0) (Gate.zmul z (S.acc (Sum.inl j)))
    rw [gs_setAcc] at hv
    rw [hv]
    simp only [Gate.value] at hw ⊢
    have e2 : (E pinv g (setAcc S (Sum.inl j) 0)).getD (S.acc (Sum.inl j)) 0 =
        val pinv g S (S.acc (Sum.inl j)) := rfl
    rw [e2]
    simp only [Sum.elim_inl, hw]
    ring
  | invp a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    have hS1 := inv_push hS0 (Gate.invp (S.acc (Sum.inl j))) hc0
    have hlen : S.gs.length < (push (setAcc S (Sum.inl j) 0)
        (Gate.invp (S.acc (Sum.inl j)))).gs.length := by
      rw [gs_push, gs_setAcc, List.length_append, List.length_singleton]
      omega
    rw [L_addTo N _ pinv g hS1 (inl_mem_D (hG.trans hj)) hlen, L_push N _ pinv g hS0.2.1, hL0]
    have hv := val_push_len pinv g (setAcc S (Sum.inl j) 0) (Gate.invp (S.acc (Sum.inl j)))
    rw [gs_setAcc] at hv
    rw [hv]
    simp only [Gate.value] at hw ⊢
    have e2 : (E pinv g (setAcc S (Sum.inl j) 0)).getD (S.acc (Sum.inl j)) 0 =
        val pinv g S (S.acc (Sum.inl j)) := rfl
    rw [e2]
    simp only [Sum.elim_inl, hw]
    ring

theorem costΦ_stepG (N : ℕ) (S : St ι κ) {j : ℕ} (hj : j < N) (G : Gate ι)
    (hG : G.RefsBelow j) :
    cst (stepG j S G) + Φ N (stepG j S G) ≤ cst S + Φ N S + 2 * opw G := by
  have h0 := Φ_setAcc N S (inl_mem_D hj) 0
  rw [ind_zero] at h0
  have hcs : cst (setAcc S (Sum.inl j) 0) = cst S := rfl
  have hic := ind_le_one (S.acc (Sum.inl j))
  cases G with
  | input i =>
    simp only [stepG, opw]
    have h1 := costΦ_addTo N (setAcc S (Sum.inl j) 0) (inr_mem_D i) (S.acc (Sum.inl j))
    omega
  | zero =>
    simp only [stepG, opw]
    omega
  | add a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG, opw]
    have h1 := costΦ_addTo N (setAcc S (Sum.inl j) 0) (inl_mem_D (hG.1.trans hj))
      (S.acc (Sum.inl j))
    have h2 := costΦ_addTo N (addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j)))
      (inl_mem_D (hG.2.trans hj)) (S.acc (Sum.inl j))
    omega
  | sub a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG, opw]
    have h1 := costΦ_addTo N (setAcc S (Sum.inl j) 0) (inl_mem_D (hG.1.trans hj))
      (S.acc (Sum.inl j))
    have h2 := costΦ_subFrom N (addTo (setAcc S (Sum.inl j) 0) (Sum.inl a) (S.acc (Sum.inl j)))
      (inl_mem_D (hG.2.trans hj)) (S.acc (Sum.inl j))
    omega
  | zmul z a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG, opw]
    have h1 := costΦ_addTo N (push (setAcc S (Sum.inl j) 0) (Gate.zmul z (S.acc (Sum.inl j))))
      (inl_mem_D (hG.trans hj)) S.gs.length
    rw [cst_push_op _ (Gate.zmul z (S.acc (Sum.inl j))) rfl, Φ_push] at h1
    have hl := ind_le_one S.gs.length
    omega
  | invp a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG, opw]
    have h1 := costΦ_addTo N (push (setAcc S (Sum.inl j) 0) (Gate.invp (S.acc (Sum.inl j))))
      (inl_mem_D (hG.trans hj)) S.gs.length
    rw [cst_push_op _ (Gate.invp (S.acc (Sum.inl j))) rfl, Φ_push] at h1
    have hl := ind_le_one S.gs.length
    omega

theorem acc_stepG (S : St ι κ) {j : ℕ} (G : Gate ι) (hG : G.RefsBelow j) {k : ℕ} (hk : j ≤ k) :
    (stepG j S G).acc (Sum.inl k) = if k = j then 0 else S.acc (Sum.inl k) := by
  have h0 : (setAcc S (Sum.inl j) 0).acc (Sum.inl k) =
      if k = j then 0 else S.acc (Sum.inl k) := by
    rw [acc_setAcc]
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, if_pos rfl]
    · have hne : (Sum.inl k : ℕ ⊕ ι) ≠ Sum.inl j := fun h => hkj (Sum.inl_injective h)
      rw [Function.update_of_ne hne, if_neg hkj]
  have hne : ∀ a, a < j → (Sum.inl k : ℕ ⊕ ι) ≠ Sum.inl a := by
    intro a ha h
    have := Sum.inl_injective h
    omega
  cases G with
  | input i =>
    simp only [stepG]
    rw [acc_addTo_ne _ _ Sum.inl_ne_inr, h0]
  | zero =>
    simp only [stepG]
    exact h0
  | add a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    rw [acc_addTo_ne _ _ (hne b hG.2), acc_addTo_ne _ _ (hne a hG.1), h0]
  | sub a b =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    rw [acc_subFrom_ne _ _ (hne b hG.2), acc_addTo_ne _ _ (hne a hG.1), h0]
  | zmul z a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    rw [acc_addTo_ne _ _ (hne a hG), acc_push]
    exact h0
  | invp a =>
    simp only [Gate.RefsBelow] at hG
    simp only [stepG]
    rw [acc_addTo_ne _ _ (hne a hG), acc_push]
    exact h0

end Step

/-! ### The whole backward pass and the initialization -/

section Pass

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

theorem back_inv (P : LinSLP ι κ) : ∀ (t : ℕ) (S : St ι κ), InvS S → InvS (back P t S)
  | 0, _, hS => hS
  | t + 1, S, hS => back_inv P t (step P t S) (inv_stepG hS t _)

theorem step_eq (P : LinSLP ι κ) {t : ℕ} (ht : t < P.gates.length) (S : St ι κ) :
    step P t S = stepG t S (P.gates[t]) := by
  unfold step
  rw [List.getD_eq_getElem _ _ ht]

theorem back_succ (P : LinSLP ι κ) (t : ℕ) (S : St ι κ) :
    back P (t + 1) S = back P t (step P t S) := rfl

theorem back_L {A : Type*} [CommRing A] (P : LinSLP ι κ) (hP : P.WellFormed) (pinv : A)
    (g : κ → A) (f : ι → A) :
    ∀ t, t ≤ P.gates.length → ∀ S : St ι κ, InvS S →
      L P.gates.length (Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f)
          pinv g (back P t S) =
        L P.gates.length (Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f)
          pinv g S := by
  intro t
  induction t with
  | zero => intro _ S _; rfl
  | succ t ih =>
    intro ht S hS
    have ht' : t < P.gates.length := by omega
    rw [back_succ, ih (by omega) (step P t S) (inv_stepG hS t _), step_eq P ht']
    exact L_stepG _ pinv g f _ hS ht' _ (hP.1 t ht') (eval_gate P hP pinv f t ht')

theorem back_cost (P : LinSLP ι κ) (hP : P.WellFormed) :
    ∀ t, t ≤ P.gates.length → ∀ S : St ι κ,
      cst (back P t S) + Φ P.gates.length (back P t S) ≤
        cst S + Φ P.gates.length S + 2 * (P.gates.take t).countP Gate.IsOp := by
  intro t
  induction t with
  | zero =>
    intro _ S
    show cst S + Φ P.gates.length S ≤
      cst S + Φ P.gates.length S + 2 * (P.gates.take 0).countP Gate.IsOp
    omega
  | succ t ih =>
    intro ht S
    have ht' : t < P.gates.length := by omega
    rw [back_succ]
    have h1 := ih (by omega) (step P t S)
    have h2 := costΦ_stepG P.gates.length S ht' (P.gates[t]) (hP.1 t ht')
    rw [← step_eq P ht'] at h2
    have h3 : (P.gates.take (t + 1)).countP Gate.IsOp =
        (P.gates.take t).countP Gate.IsOp + opw (P.gates[t]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht', Option.toList_some,
        List.countP_append, List.countP_singleton, opw_eq]
    rw [h3]
    omega

theorem back_acc (P : LinSLP ι κ) (hP : P.WellFormed) :
    ∀ t, t ≤ P.gates.length → ∀ S : St ι κ,
      (∀ k, t ≤ k → k < P.gates.length → S.acc (Sum.inl k) = 0) →
        ∀ k, k < P.gates.length → (back P t S).acc (Sum.inl k) = 0 := by
  intro t
  induction t with
  | zero => intro _ S hS k hk; exact hS k (Nat.zero_le k) hk
  | succ t ih =>
    intro ht S hS
    have ht' : t < P.gates.length := by omega
    rw [back_succ]
    refine ih (by omega) (step P t S) (fun k hk hk' => ?_)
    rw [step_eq P ht', acc_stepG S _ (hP.1 t ht') hk]
    split_ifs with h
    · rfl
    · exact hS k (by omega) hk'

theorem inv_initStep (P : LinSLP ι κ) {S : St ι κ} (hS : InvS S) (o : κ) :
    InvS (initStep P S o) := by
  unfold initStep
  refine inv_addTo (inv_push hS (Gate.input o) trivial) _ ?_
  rw [gs_push, List.length_append, List.length_singleton]
  omega

theorem init_inv (P : LinSLP ι κ) :
    ∀ (l : List κ) (S : St ι κ), InvS S → InvS (l.foldl (initStep P) S)
  | [], _, hS => hS
  | o :: l, S, hS => init_inv P l _ (inv_initStep P hS o)

theorem costΦ_initStep (P : LinSLP ι κ) (hP : P.WellFormed) (S : St ι κ) (o : κ) :
    cst (initStep P S o) + Φ P.gates.length (initStep P S o) ≤
      cst S + Φ P.gates.length S + 1 := by
  unfold initStep
  have h2 := costΦ_addTo P.gates.length (push S (Gate.input o)) (inl_mem_D (hP.2 o))
    S.gs.length
  rw [cst_push_nop S (Gate.input o) rfl, Φ_push] at h2
  have hl := ind_le_one S.gs.length
  omega

theorem init_cost (P : LinSLP ι κ) (hP : P.WellFormed) :
    ∀ (l : List κ) (S : St ι κ),
      cst (l.foldl (initStep P) S) + Φ P.gates.length (l.foldl (initStep P) S) ≤
        cst S + Φ P.gates.length S + l.length
  | [], S => by
    simp
  | o :: l, S => by
    have h1 := init_cost P hP l (initStep P S o)
    have h2 := costΦ_initStep P hP S o
    rw [List.foldl_cons, List.length_cons]
    omega

theorem init_L {A : Type*} [CommRing A] (P : LinSLP ι κ) (hP : P.WellFormed) (pinv : A)
    (g : κ → A) (f : ι → A) :
    ∀ (l : List κ) (S : St ι κ), InvS S →
      L P.gates.length (Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f)
          pinv g (l.foldl (initStep P) S) =
        L P.gates.length (Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f)
          pinv g S +
        (l.map (fun o => g o * (LinSLP.evalGates pinv f P.gates []).getD (P.out o) 0)).sum
  | [], S, _ => by
    rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | o :: l, S, hS => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons,
      init_L P hP pinv g f l (initStep P S o) (inv_initStep P hS o)]
    have hS1 := inv_push hS (Gate.input o) trivial
    have hlen : S.gs.length < (push S (Gate.input o)).gs.length := by
      rw [gs_push, List.length_append, List.length_singleton]
      omega
    have h := L_addTo P.gates.length
      (Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f) pinv g hS1
      (inl_mem_D (hP.2 o)) hlen
    unfold initStep
    rw [h, L_push _ _ _ _ hS.2.1, val_push_len]
    simp only [Gate.value, Sum.elim_inl]
    ring

theorem inv_start : InvS (start : St ι κ) := by
  refine ⟨⟨[], rfl⟩, fun x => ?_, fun t ht => ?_⟩
  · show 0 < 1
    omega
  · have ht' : t < 1 := ht
    have : t = 0 := by omega
    subst this
    trivial

theorem cst_start : cst (start : St ι κ) = 0 := rfl

theorem Φ_start (N : ℕ) : Φ N (start : St ι κ) = 0 := by
  unfold Φ
  refine Finset.sum_eq_zero (fun x _ => ?_)
  exact ind_zero

theorem L_start {A : Type*} [CommRing A] (N : ℕ) (W : ℕ ⊕ ι → A) (pinv : A) (g : κ → A) :
    L N W pinv g (start : St ι κ) = 0 := by
  unfold L
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have : (start : St ι κ).acc x = 0 := rfl
  rw [this, val_zero inv_start]
  ring

end Pass

end P2M_c940300b

open P2M_c940300b in
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] (P : LinSLP ι κ)
    (hP : P.WellFormed) :
    ∃ P' : LinSLP κ ι, P'.WellFormed ∧ P'.cost ≤ 2 * P.cost + Fintype.card κ ∧
      ∀ (A : Type u) [CommRing A] (pinv : A) (f : ι → A) (g : κ → A),
        ∑ o, g o * P.eval pinv f o = ∑ i, P'.eval pinv g i * f i := by
  classical
  obtain ⟨S0, hS0⟩ : ∃ S0 : St ι κ,
      S0 = ((Finset.univ : Finset κ).toList).foldl (initStep P) start := ⟨_, rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : St ι κ, Sf = back P P.gates.length S0 := ⟨_, rfl⟩
  have hInv0 : InvS S0 := by
    rw [hS0]
    exact init_inv P _ start inv_start
  have hInvf : InvS Sf := by
    rw [hSf]
    exact back_inv P P.gates.length S0 hInv0
  refine ⟨⟨Sf.gs, fun i => Sf.acc (Sum.inr i)⟩,
    ⟨fun k hk => hInvf.2.2 k hk, fun i => hInvf.2.1 _⟩, ?_, ?_⟩
  · have h1 := back_cost P hP P.gates.length le_rfl S0
    rw [← hSf, List.take_length] at h1
    have h2 := init_cost P hP ((Finset.univ : Finset κ).toList) start
    rw [← hS0, cst_start, Φ_start, Finset.length_toList, Finset.card_univ] at h2
    show cst Sf ≤ 2 * P.gates.countP Gate.IsOp + Fintype.card κ
    omega
  · intro A _ pinv f g
    have hL0 := init_L P hP pinv g f ((Finset.univ : Finset κ).toList) start inv_start
    rw [← hS0, L_start, zero_add] at hL0
    have hLf := back_L P hP pinv g f P.gates.length le_rfl S0 hInv0
    rw [← hSf] at hLf
    have hacc := back_acc P hP P.gates.length le_rfl S0
      (fun k hk hk' => absurd hk' (not_lt.mpr hk))
    rw [← hSf] at hacc
    have hlhs : ∑ o, g o * P.eval pinv f o =
        (((Finset.univ : Finset κ).toList).map
          (fun o => g o * (LinSLP.evalGates pinv f P.gates []).getD (P.out o) 0)).sum := by
      exact (Finset.sum_map_toList _ _).symm
    rw [hlhs, ← hL0, ← hLf]
    unfold L D
    have hz : ∀ x ∈ Finset.range P.gates.length,
        val pinv g Sf (Sf.acc (Sum.inl x)) *
          Sum.elim (fun k => (LinSLP.evalGates pinv f P.gates []).getD k 0) f (Sum.inl x) = 0 := by
      intro x hx
      rw [hacc x (Finset.mem_range.mp hx), val_zero hInvf, zero_mul]
    rw [Finset.sum_disjSum, Finset.sum_eq_zero hz, zero_add]
    rfl

