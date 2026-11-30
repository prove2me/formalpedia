-- Prove2me | solution 1 for RSGPaper.prop_3_3_recognition_in_np
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T13:04:37.75934+00:00
-- url     : https://prove2.me/submissions/fe8e3098-9bdb-4d96-93f8-00e27ec99fc7

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

-- ===== Work_NPBridge =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition Turing.MultiTapeTM

theorem polyTime_of_tidy {f : Word → Bool}
    (h : ComputableTidilyInPolyTime f encBits encBool) :
    PolyTime Computability.encodeBool f := by
  have h2 : ComputableInPolyTime f encBits encBool :=
    h.exists_computableInTimeAndSpaceOfLength
  exact computableInPolyTime_to_tm2 h2

end RSGPaper.NP


-- ===== Work_NPTest =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem bitsToList : ComputableTidilyInPolyTime (fun w : List Bool => w) encBits (encList encBool) :=
  (bits_encList_polyTime encBool).1.tidy

theorem idxOfBits {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List Bool} {value : γ → Bool}
    (hlist : ComputableTidilyInPolyTime list encIn encBits)
    (hvalue : ComputableTidilyInPolyTime value encIn encBool) :
    ComputableTidilyInPolyTime (fun x => (list x).idxOf (value x)) encIn encUnary :=
  idxOfWithInput (bitsToList.comp hlist) hvalue

def lenW (u : Word) : ℕ := u.idxOf false
def wPart (u : Word) : Word := (u.drop (lenW u + 1)).take (lenW u)
def cPart (u : Word) : Word := u.drop (lenW u + 1 + lenW u)
def nV (u : Word) : ℕ := (wPart u).idxOf false

@[fun_prop] theorem lenW_pt : ComputableTidilyInPolyTime lenW encBits encUnary :=
  idxOfBits id' (const false)

theorem wPart_pt : ComputableTidilyInPolyTime wPart encBits encBits := by
  unfold wPart
  exact bitsTakeWithInput (bitsDropWithInput id' (unary_add.comp (lenW_pt.prod (const 1)))) lenW_pt

@[fun_prop] theorem wPart_pt' : ComputableTidilyInPolyTime wPart encBits encBits := wPart_pt

theorem cPart_pt : ComputableTidilyInPolyTime cPart encBits encBits := by
  unfold cPart
  fun_prop

theorem nV_pt : ComputableTidilyInPolyTime nV encBits encUnary := by
  unfold nV
  exact idxOfBits wPart_pt (const false)

end RSGPaper.NP

namespace RSGPaper.NP
open RSGRecognition Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

@[fun_prop] theorem nV_pt' : ComputableTidilyInPolyTime nV encBits encUnary := nV_pt
@[fun_prop] theorem cPart_pt' : ComputableTidilyInPolyTime cPart encBits encBits := cPart_pt

def allBelow (n : ℕ) (P : ℕ → Bool) : Bool := (List.range n).all P
def anyBelow (n : ℕ) (P : ℕ → Bool) : Bool := (List.range n).any P

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem allBelow_pt {N : γ → ℕ} {P : γ → ℕ → Bool}
    (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hP : ComputableTidilyInPolyTime (fun p : γ × ℕ => P p.1 p.2) (encPair encIn encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => allBelow (N x) (P x)) encIn encBool :=
  allWithInput (range.comp hN) hP

@[fun_prop] theorem anyBelow_pt {N : γ → ℕ} {P : γ → ℕ → Bool}
    (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hP : ComputableTidilyInPolyTime (fun p : γ × ℕ => P p.1 p.2) (encPair encIn encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => anyBelow (N x) (P x)) encIn encBool :=
  anyWithInput (range.comp hN) hP

def adjAt (u : Word) (i j : ℕ) : Bool := (wPart u).getD (nV u + 1 + (i * nV u + j)) false

@[fun_prop] theorem adjAt_pt {U : γ → Word} {I J : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (hI : ComputableTidilyInPolyTime I encIn encUnary)
    (hJ : ComputableTidilyInPolyTime J encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => adjAt (U x) (I x) (J x)) encIn encBool := by
  unfold adjAt
  have hn := nV_pt.comp hU
  exact bitsGetDWithInput (wPart_pt.comp hU)
    (unary_add.comp ((unary_add.comp (hn.prod (const 1))).prod
      (unary_add.comp ((unary_mul.comp (hI.prod hn)).prod hJ)))) false

def graphOK (u : Word) : Bool :=
  decide (nV u < (wPart u).length) && ((wPart u).length == nV u + 1 + nV u * nV u) &&
    allBelow (nV u) (fun i => allBelow (nV u) (fun j => adjAt u i j == adjAt u j i) && !adjAt u i i)

theorem graphOK_pt : ComputableTidilyInPolyTime graphOK encBits encBool := by
  unfold graphOK
  fun_prop

end RSGPaper.NP

namespace RSGPaper.NP
open RSGRecognition Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The image of `i` under the `k`-th certificate permutation: the position of the first `true`
in row `i` of the `k`-th `n × n` block. -/
def img (u : Word) (k i : ℕ) : ℕ :=
  (((cPart u).drop (k * (nV u * nV u) + i * nV u)).take (nV u)).idxOf true

@[fun_prop] theorem img_pt {U : γ → Word} {K I : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (hK : ComputableTidilyInPolyTime K encIn encUnary)
    (hI : ComputableTidilyInPolyTime I encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => img (U x) (K x) (I x)) encIn encUnary := by
  unfold img
  have hn := nV_pt.comp hU
  exact idxOfBits (bitsTakeWithInput (bitsDropWithInput (cPart_pt.comp hU)
    (unary_add.comp ((unary_mul.comp (hK.prod (unary_mul.comp (hn.prod hn)))).prod
      (unary_mul.comp (hI.prod hn))))) hn) (const true)

def pk (u : Word) (i j : ℕ) : ℕ := i * nV u + j

@[fun_prop] theorem min_pt {A B : γ → ℕ}
    (hA : ComputableTidilyInPolyTime A encIn encUnary)
    (hB : ComputableTidilyInPolyTime B encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => min (A x) (B x)) encIn encUnary :=
  unary_min.comp (hA.prod hB)

@[fun_prop] theorem max_pt {A B : γ → ℕ}
    (hA : ComputableTidilyInPolyTime A encIn encUnary)
    (hB : ComputableTidilyInPolyTime B encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => max (A x) (B x)) encIn encUnary :=
  unary_max.comp (hA.prod hB)

def autOK (u : Word) (k : ℕ) : Bool :=
  allBelow (nV u) fun i => decide (img u k i < nV u) && (img u k (img u k i) == i) &&
    allBelow (nV u) fun j => adjAt u (img u k i) (img u k j) == adjAt u i j

def notId (u : Word) (k : ℕ) : Bool := anyBelow (nV u) fun i => !(img u k i == i)

def vertOK (u : Word) (v : ℕ) : Bool :=
  autOK u (pk u v v) && notId u (pk u v v) && (img u (pk u v v) v == v) &&
    allBelow (nV u) fun w => !adjAt u v w || !(img u (pk u v v) w == w)

def edgeOK (u : Word) (i j : ℕ) : Bool :=
  autOK u (pk u i j) && notId u (pk u i j) && (img u (pk u i j) i == j) &&
    (img u (pk u i j) j == i)

def isEdge (u : Word) (i j : ℕ) : Bool := decide (i < j) && adjAt u i j

def validIdx (u : Word) (i j : ℕ) : Bool := (i == j) || isEdge u i j

def allIdx (u : Word) (P : ℕ → ℕ → Bool) : Bool :=
  allBelow (nV u) fun i => allBelow (nV u) fun j => !validIdx u i j || P i j

def loos (u : Word) (a1 a2 b1 b2 : ℕ) : Bool :=
  allBelow (nV u) fun x =>
    img u (pk u (min (img u (pk u a1 a2) b1) (img u (pk u a1 a2) b2))
      (max (img u (pk u a1 a2) b1) (img u (pk u a1 a2) b2))) (img u (pk u a1 a2) x) ==
    img u (pk u a1 a2) (img u (pk u b1 b2) x)

def vigVerify (u : Word) : Bool := graphOK u && allBelow (nV u) (vertOK u)

def eigVerify (u : Word) : Bool :=
  graphOK u && allBelow (nV u) fun i => allBelow (nV u) fun j => !isEdge u i j || edgeOK u i j

def rsgVerify (u : Word) : Bool :=
  graphOK u &&
    (allBelow (nV u) fun i => allBelow (nV u) fun j =>
      !validIdx u i j || ((!(i == j) || vertOK u i) && ((i == j) || edgeOK u i j))) &&
    (allBelow (nV u) fun a1 => allBelow (nV u) fun a2 => !validIdx u a1 a2 ||
      allBelow (nV u) fun b1 => allBelow (nV u) fun b2 => !validIdx u b1 b2 || loos u a1 a2 b1 b2)

theorem vig_pt : ComputableTidilyInPolyTime vigVerify encBits encBool := by
  unfold vigVerify graphOK vertOK autOK notId pk
  fun_prop

theorem eig_pt : ComputableTidilyInPolyTime eigVerify encBits encBool := by
  unfold eigVerify graphOK edgeOK autOK notId pk isEdge
  fun_prop

end RSGPaper.NP


-- ===== Work_NPTest2 =====
namespace RSGPaper.NP
open RSGRecognition Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem loos_pt {U : γ → Word} {A1 A2 B1 B2 : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (h1 : ComputableTidilyInPolyTime A1 encIn encUnary)
    (h2 : ComputableTidilyInPolyTime A2 encIn encUnary)
    (h3 : ComputableTidilyInPolyTime B1 encIn encUnary)
    (h4 : ComputableTidilyInPolyTime B2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => loos (U x) (A1 x) (A2 x) (B1 x) (B2 x)) encIn encBool := by
  unfold loos pk
  fun_prop

@[fun_prop] theorem validIdx_pt {U : γ → Word} {A1 A2 : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (h1 : ComputableTidilyInPolyTime A1 encIn encUnary)
    (h2 : ComputableTidilyInPolyTime A2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => validIdx (U x) (A1 x) (A2 x)) encIn encBool := by
  unfold validIdx isEdge
  fun_prop

@[fun_prop] theorem vertOK_pt {U : γ → Word} {A1 : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (h1 : ComputableTidilyInPolyTime A1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => vertOK (U x) (A1 x)) encIn encBool := by
  unfold vertOK autOK notId pk
  fun_prop

@[fun_prop] theorem edgeOK_pt {U : γ → Word} {A1 A2 : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (h1 : ComputableTidilyInPolyTime A1 encIn encUnary)
    (h2 : ComputableTidilyInPolyTime A2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => edgeOK (U x) (A1 x) (A2 x)) encIn encBool := by
  unfold edgeOK autOK notId pk
  fun_prop

@[fun_prop] theorem graphOK_pt' {U : γ → Word} (hU : ComputableTidilyInPolyTime U encIn encBits) :
    ComputableTidilyInPolyTime (fun x => graphOK (U x)) encIn encBool := graphOK_pt.comp hU

def loosRow (u : Word) (a1 a2 : ℕ) : Bool :=
  allBelow (nV u) fun b1 => allBelow (nV u) fun b2 => !validIdx u b1 b2 || loos u a1 a2 b1 b2

@[fun_prop] theorem loosRow_pt {U : γ → Word} {A1 A2 : γ → ℕ}
    (hU : ComputableTidilyInPolyTime U encIn encBits)
    (h1 : ComputableTidilyInPolyTime A1 encIn encUnary)
    (h2 : ComputableTidilyInPolyTime A2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => loosRow (U x) (A1 x) (A2 x)) encIn encBool := by
  unfold loosRow
  fun_prop

theorem rsg_pt : ComputableTidilyInPolyTime rsgVerify encBits encBool := by
  have : rsgVerify = fun u => graphOK u &&
    (allBelow (nV u) fun i => allBelow (nV u) fun j =>
      !validIdx u i j || ((!(i == j) || vertOK u i) && ((i == j) || edgeOK u i j))) &&
    (allBelow (nV u) fun a1 => allBelow (nV u) fun a2 => !validIdx u a1 a2 || loosRow u a1 a2) := rfl
  rw [this]
  fun_prop

end RSGPaper.NP


-- ===== Work_NPParse =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition

/-! ### `idxOf` -/

lemma idxOf_eq_of {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {k : ℕ}
    (hk : k < l.length) (hka : l[k] = a) (hlt : ∀ j (hj : j < k), l[j]'(hj.trans hk) ≠ a) :
    l.idxOf a = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hka
      subst hka
      simp [List.idxOf_cons_self]
    | succ k =>
      have hb : b ≠ a := by
        have := hlt 0 (Nat.succ_pos k)
        simpa using this
      rw [List.idxOf_cons_ne _ hb]
      congr 1
      exact ih (by simpa using hk) (by simpa using hka) fun j hj => by
        have := hlt (j + 1) (by omega)
        simpa using this

lemma getElem_lt_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {j : ℕ}
    (hj : j < l.idxOf a) (hjl : j < l.length) : l[j] ≠ a := by
  induction l generalizing j with
  | nil => simp at hjl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp [List.idxOf_cons_self] at hj
    · rw [List.idxOf_cons_ne _ hb] at hj
      cases j with
      | zero => simpa using hb
      | succ j => simpa using ih (by omega) (by simpa using hjl)

lemma idxOf_replicate_append (L : ℕ) (rest : List Bool) :
    (List.replicate L true ++ false :: rest).idxOf false = L := by
  apply idxOf_eq_of (by simp)
  · simp [List.getElem_append_right]
  · intro j hj
    rw [List.getElem_append_left (by simpa using hj)]
    simp

/-! ### Splitting `frame w ++ c` -/

section Split

variable (w c : Word)

lemma frame_eq : frame w = List.replicate w.length true ++ false :: w := by
  simp [frame]

lemma lenW_frame : lenW (frame w ++ c) = w.length := by
  unfold lenW
  rw [frame_eq, List.append_assoc, List.cons_append]
  exact idxOf_replicate_append _ _

lemma wPart_frame : wPart (frame w ++ c) = w := by
  unfold wPart
  rw [lenW_frame, frame_eq]
  simp [List.drop_append, List.take_append]

lemma cPart_frame : cPart (frame w ++ c) = c := by
  unfold cPart
  rw [lenW_frame]
  have h1 : (frame w ++ c).drop (w.length + 1) = w ++ c := by
    rw [frame_eq, List.append_assoc, List.cons_append,
      show w.length + 1 = (List.replicate w.length true).length + 1 by simp, List.drop_append]
    simp
  rw [← List.drop_drop, h1]
  simp

end Split

/-! ### Decoding a graph word -/

lemma flatten_ofFn {n : ℕ} (f : Fin n → Fin n → Bool) :
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => f i j).flatten =
      List.ofFn fun t : Fin (n * n) =>
        f ⟨t / n, Nat.div_lt_of_lt_mul t.isLt⟩
          ⟨t % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
            have := t.isLt; simp [h] at this)⟩ := by
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  congr 1
  · ext
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · ext
    simp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

lemma matrix_getD {n : ℕ} (f : Fin n → Fin n → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => f i j).flatten).getD (i * n + j) false =
      f ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [flatten_ofFn]
  have hlt : i * n + j < n * n := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  have hn : 0 < n := by omega
  congr 1
  · ext; simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  · ext; simp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (c : Word)

lemma graphWord_eq : graphWord G adj = List.replicate n true ++ false ::
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j)).flatten := by
  simp [graphWord]

lemma nV_graph : nV (frame (graphWord G adj) ++ c) = n := by
  unfold nV
  rw [wPart_frame, graphWord_eq]
  exact idxOf_replicate_append _ _

lemma length_graphWord : (graphWord G adj).length = n + 1 + n * n := by
  rw [graphWord_eq]
  simp [flatten_ofFn]
  omega

lemma adjAt_graph {i j : ℕ} (hi : i < n) (hj : j < n) :
    adjAt (frame (graphWord G adj) ++ c) i j = @decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) (adj _ _) := by
  unfold adjAt
  rw [wPart_frame, nV_graph, graphWord_eq]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_replicate]
  rw [show n + 1 + (i * n + j) - n = (i * n + j) + 1 by omega, List.getD_cons_succ]
  exact matrix_getD (fun a b => @decide (G.Adj a b) (adj a b)) hi hj

lemma graphOK_graph : graphOK (frame (graphWord G adj) ++ c) = true := by
  unfold graphOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allBelow, List.all_eq_true,
    List.mem_range, Bool.not_eq_true']
  rw [wPart_frame, nV_graph, length_graphWord]
  refine ⟨⟨by omega, rfl⟩, fun i hi => ⟨fun j hj => ?_, ?_⟩⟩
  · rw [adjAt_graph G adj c hi hj, adjAt_graph G adj c hj hi]
    simp only [decide_eq_decide]
    exact G.adj_comm _ _
  · rw [adjAt_graph G adj c hi hi]
    simp

end Graph

/-! ### Recovering a graph from a well-formed word -/

/-- The graph read off the adjacency bits of `u`. -/
def graphOf (u : Word) : SimpleGraph (Fin (nV u)) where
  Adj i j := i ≠ j ∧ adjAt u i j = true ∧ adjAt u j i = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphOf_dec (u : Word) : DecidableRel (graphOf u).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ adjAt u i j = true ∧ adjAt u j i = true))

lemma graphOK_spec {u : Word} (h : graphOK u = true) :
    nV u < (wPart u).length ∧ (wPart u).length = nV u + 1 + nV u * nV u ∧
      (∀ i < nV u, ∀ j < nV u, adjAt u i j = adjAt u j i) ∧ ∀ i < nV u, adjAt u i i = false := by
  unfold graphOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allBelow, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, fun i hi j hj => (h.2 i hi).1 j hj, fun i hi => (h.2 i hi).2⟩

lemma graphOf_adj {u : Word} (h : graphOK u = true) (i j : Fin (nV u)) :
    (graphOf u).Adj i j ↔ adjAt u i j = true := by
  obtain ⟨-, -, hsymm, hirr⟩ := graphOK_spec h
  constructor
  · exact fun h => h.2.1
  · intro hij
    refine ⟨fun he => ?_, hij, by rw [← hsymm _ i.isLt _ j.isLt]; exact hij⟩
    subst he
    rw [hirr _ i.isLt] at hij
    exact Bool.false_ne_true hij

lemma wPart_eq_graphWord {u : Word} (h : graphOK u = true) :
    wPart u = graphWord (graphOf u) (graphOf_dec u) := by
  obtain ⟨hlt, hlen, -, -⟩ := graphOK_spec h
  have hn : (wPart u).idxOf false = (nV u) := rfl
  have hlen2 := length_graphWord (graphOf u) (graphOf_dec u)
  rw [graphWord_eq] at hlen2 ⊢
  apply List.ext_getElem
  · rw [hlen2, hlen]
  intro t ht1 ht2
  by_cases htn : t < (nV u)
  · rw [List.getElem_append_left (by simpa using htn)]
    simp only [List.getElem_replicate]
    have := getElem_lt_idxOf (l := (wPart u)) (a := false) (by rw [hn]; exact htn) ht1
    simpa using this
  · rw [List.getElem_append_right (by simpa using htn)]
    simp only [List.length_replicate]
    by_cases htn' : t = (nV u)
    · subst htn'
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have := List.getElem_idxOf (xs := (wPart u)) (x := false) (by rw [hn]; exact hlt)
      simpa [hn] using this
    · have hpos : 0 < t - (nV u) := by omega
      obtain ⟨s, hs⟩ : ∃ s, t - (nV u) = s + 1 := ⟨t - (nV u) - 1, by omega⟩
      simp only [hs, List.getElem_cons_succ]
      simp only [flatten_ofFn, List.getElem_ofFn]
      have hsn : s < (nV u) * (nV u) := by
        have : t < (nV u) + 1 + (nV u) * (nV u) := hlen ▸ ht1
        omega
      have hn0 : 0 < (nV u) := by
        rcases Nat.eq_zero_or_pos (nV u) with h0 | h0
        · rw [h0] at hsn; simp at hsn
        · exact h0
      have hi : s / (nV u) < (nV u) := Nat.div_lt_of_lt_mul hsn
      have hj : s % (nV u) < (nV u) := Nat.mod_lt _ hn0
      have hdec : (graphOf u).Adj ⟨s / (nV u), hi⟩ ⟨s % (nV u), hj⟩ ↔ adjAt u (s / (nV u)) (s % (nV u)) = true :=
        graphOf_adj h _ _
      simp only [decide_eq_decide.mpr hdec, Bool.decide_eq_true]
      unfold adjAt
      rw [List.getD_eq_getElem _ _ (by
        have : s / (nV u) * (nV u) + s % (nV u) = s := Nat.div_add_mod' s (nV u)
        omega)]
      congr 1
      have : s / (nV u) * (nV u) + s % (nV u) = s := Nat.div_add_mod' s (nV u)
      omega

end RSGPaper.NP


-- ===== Work_NPCert =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition

/-! ### Encoding a family of permutations as a certificate -/

section Arith

lemma decomp_div {n k i j : ℕ} (hi : i < n) (hj : j < n) :
    (k * (n * n) + i * n + j) / (n * n) = k := by
  have hn : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  have h : i * n + j < n * n := by nlinarith
  rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, Nat.zero_add]

lemma decomp_mod {n k i j : ℕ} (hi : i < n) (hj : j < n) :
    (k * (n * n) + i * n + j) % (n * n) = i * n + j := by
  have h : i * n + j < n * n := by nlinarith
  rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

lemma pair_div {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]

lemma pair_mod {n i j : ℕ} (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma full_mod {n k i j : ℕ} (hj : j < n) : (k * (n * n) + i * n + j) % n = j := by
  rw [show k * (n * n) + i * n + j = (k * n + i) * n + j by ring]
  exact pair_mod hj

end Arith

/-- The bits of the permutation tables `F k` for `k < n²`, each an `n × n` matrix. -/
def certOf (n : ℕ) (F : ℕ → ℕ → ℕ) : Word :=
  List.ofFn fun t : Fin (n * n * (n * n)) => decide (F (t / (n * n)) (t % (n * n) / n) = t % n)

lemma certOf_length (n : ℕ) (F : ℕ → ℕ → ℕ) : (certOf n F).length = n * n * (n * n) := by
  simp [certOf]

lemma img_certOf {n : ℕ} {u : Word} (F : ℕ → ℕ → ℕ) (hc : cPart u = certOf n F) (hn : nV u = n)
    {k i : ℕ} (hk : k < n * n) (hi : i < n) (hF : F k i < n) : img u k i = F k i := by
  unfold img
  rw [hc, hn]
  have hbase : k * (n * n) + i * n + n ≤ n * n * (n * n) := by
    have : k * (n * n) + (n * n) ≤ n * n * (n * n) := by nlinarith
    nlinarith
  have hlen : F k i < (List.take n (List.drop (k * (n * n) + i * n) (certOf n F))).length := by
    simp [certOf_length]; omega
  refine idxOf_eq_of hlen ?_ ?_
  · simp only [List.getElem_take, List.getElem_drop, certOf, List.getElem_ofFn]
    rw [decide_eq_true_iff, decomp_div hi hF, decomp_mod hi hF, pair_div hF, full_mod hF]
  · intro j hj
    have hjn : j < n := hj.trans hF
    simp only [List.getElem_take, List.getElem_drop, certOf, List.getElem_ofFn]
    rw [ne_eq, decide_eq_true_iff, decomp_div hi hjn, decomp_mod hi hjn, pair_div hjn,
      full_mod hjn]
    omega

/-- The certificate built from a family of permutations indexed by pairs. -/
def tableOf {n : ℕ} (g : Fin n → Fin n → Equiv.Perm (Fin n)) (k x : ℕ) : ℕ :=
  if h : x < n ∧ k / n < n ∧ k % n < n then (g ⟨k / n, h.2.1⟩ ⟨k % n, h.2.2⟩ ⟨x, h.1⟩).val else 0

lemma tableOf_lt {n : ℕ} (g : Fin n → Fin n → Equiv.Perm (Fin n)) {k x : ℕ} (hx : x < n) :
    tableOf g k x < n := by
  unfold tableOf
  split_ifs
  · exact Fin.isLt _
  · omega

lemma tableOf_pk {n : ℕ} (g : Fin n → Fin n → Equiv.Perm (Fin n)) (i j x : Fin n) :
    tableOf g (i * n + j) x = (g i j x).val := by
  unfold tableOf
  rw [dif_pos ⟨x.isLt, by rw [pair_div j.isLt]; exact i.isLt, by rw [pair_mod j.isLt]; exact j.isLt⟩]
  congr 3
  · ext; exact pair_div j.isLt
  · ext; exact pair_mod j.isLt

/-- The input word for a graph and a pair-indexed permutation family. -/
def instWord {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (g : Fin n → Fin n → Equiv.Perm (Fin n)) : Word :=
  frame (graphWord G adj) ++ certOf n (tableOf g)

section Inst

variable {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
  (g : Fin n → Fin n → Equiv.Perm (Fin n))

lemma inst_nV : nV (instWord G adj g) = n := nV_graph G adj _

lemma inst_adj (i j : Fin n) : adjAt (instWord G adj g) i j = @decide (G.Adj i j) (adj i j) :=
  adjAt_graph G adj _ i.isLt j.isLt

lemma inst_img (i j x : Fin n) : img (instWord G adj g) (pk (instWord G adj g) i j) x =
    (g i j x).val := by
  have hk : (i : ℕ) * n + j < n * n := by nlinarith [i.isLt, j.isLt]
  unfold pk
  have hc : cPart (instWord G adj g) = certOf n (tableOf g) := cPart_frame _ _
  rw [inst_nV, img_certOf (tableOf g) hc (inst_nV G adj g) hk x.isLt
    (tableOf_lt g x.isLt), tableOf_pk]

lemma inst_graphOK : graphOK (instWord G adj g) = true := graphOK_graph G adj _

lemma inst_cert_length : (certOf n (tableOf g)).length ≤ ((graphWord G adj).length) ^ 2 := by
  rw [certOf_length, length_graphWord]
  nlinarith

end Inst

/-! ### Reading permutations back -/

section Read

variable (u : Word)

lemma autOK_spec {k : ℕ} (h : autOK u k = true) :
    ∀ i < nV u, img u k i < nV u ∧ img u k (img u k i) = i ∧
      ∀ j < nV u, adjAt u (img u k i) (img u k j) = adjAt u i j := by
  unfold autOK at h
  simpa [allBelow, List.all_eq_true, List.mem_range, and_assoc] using h

/-- The permutation encoded by the `k`-th table, when that table passes `autOK`. -/
def permOf {k : ℕ} (h : autOK u k = true) : Equiv.Perm (Fin (nV u)) where
  toFun i := ⟨img u k i, ((autOK_spec u h) i i.isLt).1⟩
  invFun i := ⟨img u k i, ((autOK_spec u h) i i.isLt).1⟩
  left_inv i := Fin.ext ((autOK_spec u h) i i.isLt).2.1
  right_inv i := Fin.ext ((autOK_spec u h) i i.isLt).2.1

lemma permOf_apply {k : ℕ} (h : autOK u k = true) (i : Fin (nV u)) :
    (permOf u h i).val = img u k i := rfl

lemma permOf_mem {k : ℕ} (hg : graphOK u = true) (h : autOK u k = true) :
    permOf u h ∈ GraphAut (graphOf u) := by
  intro a b
  rw [graphOf_adj hg, graphOf_adj hg, permOf_apply, permOf_apply]
  rw [((autOK_spec u h) a a.isLt).2.2 b b.isLt]

lemma permOf_sq {k : ℕ} (h : autOK u k = true) : permOf u h * permOf u h = 1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rw [permOf_apply, permOf_apply]
  exact ((autOK_spec u h) i i.isLt).2.1

lemma permOf_ne_one {k : ℕ} (h : autOK u k = true) (h' : notId u k = true) :
    permOf u h ≠ 1 := by
  unfold notId at h'
  simp only [anyBelow, List.any_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at h'
  obtain ⟨i, hi, hne⟩ := h'
  intro h1
  apply hne
  have := congrArg (fun π : Equiv.Perm (Fin (nV u)) => (π ⟨i, hi⟩).val) h1
  simpa [permOf_apply] using this

end Read

/-! ### Writing permutations -/

section Write

variable {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
  (g : Fin n → Fin n → Equiv.Perm (Fin n))

lemma autOK_inst (i j : Fin n) (hmem : g i j ∈ GraphAut G) (hsq : g i j * g i j = 1) :
    autOK (instWord G adj g) (pk (instWord G adj g) i j) = true := by
  unfold autOK
  simp only [allBelow, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  rw [inst_nV]
  intro x hx
  have e1 := inst_img G adj g i j ⟨x, hx⟩
  have hlt : (g i j ⟨x, hx⟩).val < n := Fin.isLt _
  refine ⟨⟨by rw [e1]; exact hlt, ?_⟩, fun y hy => ?_⟩
  · rw [e1, inst_img G adj g i j ⟨_, hlt⟩]
    have := congrArg (fun π : Equiv.Perm (Fin n) => (π ⟨x, hx⟩).val) hsq
    simpa using this
  · rw [e1, inst_img G adj g i j ⟨y, hy⟩, inst_adj G adj g ⟨_, hlt⟩ ⟨_, Fin.isLt _⟩,
      inst_adj G adj g ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [Fin.eta, decide_eq_decide]
    exact hmem _ _

lemma notId_inst (i j : Fin n) (hne : g i j ≠ 1) :
    notId (instWord G adj g) (pk (instWord G adj g) i j) = true := by
  unfold notId
  simp only [anyBelow, List.any_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq]
  rw [inst_nV]
  by_contra hall
  push Not at hall
  apply hne
  ext x
  have := hall x x.isLt
  rw [inst_img G adj g i j x] at this
  simpa using this

end Write

end RSGPaper.NP


-- ===== Work_NPMain =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition

lemma cert_bound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (g : Fin n → Fin n → Equiv.Perm (Fin n)) :
    (certOf n (tableOf g)).length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval (graphWord G adj).length := by
  simpa using inst_cert_length G adj g

lemma graphAut_ext {V : Type} {G : SimpleGraph V} {f h : GraphAut G} (e : f.val = h.val) : f = h :=
  Subtype.ext e

/-- A graph automorphism given by a `permOf`. -/
def autOf (u : Word) {k : ℕ} (hg : graphOK u = true) (h : autOK u k = true) : GraphAut (graphOf u) :=
  ⟨permOf u h, permOf_mem u hg h⟩

lemma autOf_val (u : Word) {k : ℕ} (hg : graphOK u = true) (h : autOK u k = true) (i : Fin (nV u)) :
    ((autOf u hg h).val i).val = img u k i := rfl

lemma autOf_sq (u : Word) {k : ℕ} (hg : graphOK u = true) (h : autOK u k = true) :
    autOf u hg h * autOf u hg h = 1 :=
  Subtype.ext (permOf_sq u h)

lemma autOf_ne_one (u : Word) {k : ℕ} (hg : graphOK u = true) (h : autOK u k = true)
    (h' : notId u k = true) : autOf u hg h ≠ 1 := fun e =>
  permOf_ne_one u h h' (congrArg Subtype.val e)

/-! ### Vertex involutive graphs -/

lemma vertOK_spec {u : Word} {v : ℕ} (h : vertOK u v = true) :
    autOK u (pk u v v) = true ∧ notId u (pk u v v) = true ∧ img u (pk u v v) v = v ∧
      ∀ w < nV u, adjAt u v w = true → img u (pk u v v) w ≠ w := by
  unfold vertOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, allBelow, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun w hw hadj => ?_⟩
  rcases h.2 w hw with h1 | h1
  · rw [hadj] at h1; exact absurd h1 (by decide)
  · exact h1

theorem vig_inNP : InNP vigLanguage := by
  refine ⟨Polynomial.X ^ 2, vigVerify, polyTime_of_tidy vig_pt, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨n, G, adj, rfl, hG⟩
    classical
    choose f hf using hG
    let g : Fin n → Fin n → Equiv.Perm (Fin n) := fun i j => if i = j then (f i).val else 1
    refine ⟨certOf n (tableOf g), cert_bound G adj g, ?_⟩
    change vigVerify (instWord G adj g) = true
    unfold vigVerify
    rw [inst_graphOK, Bool.true_and]
    simp only [allBelow, List.all_eq_true, List.mem_range]
    rw [inst_nV]
    intro v hv
    have hgv : g ⟨v, hv⟩ ⟨v, hv⟩ = (f ⟨v, hv⟩).val := if_pos rfl
    obtain ⟨hsq, hne, hfix, hmove⟩ := hf ⟨v, hv⟩
    unfold vertOK
    simp only [Bool.and_eq_true, beq_iff_eq, allBelow, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    rw [inst_nV]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun x hx => ?_⟩
    · apply autOK_inst G adj g ⟨v, hv⟩ ⟨v, hv⟩
      · rw [hgv]; exact (f _).property
      · rw [hgv]; exact congrArg Subtype.val hsq
    · apply notId_inst G adj g ⟨v, hv⟩ ⟨v, hv⟩
      rw [hgv]; exact fun h => hne (Subtype.ext h)
    · have := inst_img G adj g ⟨v, hv⟩ ⟨v, hv⟩ ⟨v, hv⟩
      simp only at this
      rw [this, hgv, hfix]
    · have himg := inst_img G adj g ⟨v, hv⟩ ⟨v, hv⟩ ⟨x, hx⟩
      simp only at himg
      rw [himg, inst_adj G adj g ⟨v, hv⟩ ⟨x, hx⟩, hgv]
      by_cases hadj : G.Adj ⟨v, hv⟩ ⟨x, hx⟩
      · right
        intro e
        exact hmove _ hadj (Fin.ext e)
      · left
        simpa using hadj
  · rintro ⟨cert, -, hv⟩
    set u := frame w ++ cert
    have hvu : vigVerify u = true := hv
    unfold vigVerify at hvu
    rw [Bool.and_eq_true] at hvu
    obtain ⟨hg, hall⟩ := hvu
    simp only [allBelow, List.all_eq_true, List.mem_range] at hall
    have hw : w = graphWord (graphOf u) (graphOf_dec u) := by
      rw [← wPart_eq_graphWord hg, wPart_frame]
    refine ⟨nV u, graphOf u, graphOf_dec u, hw, fun v => ?_⟩
    obtain ⟨hA, hN, hfix, hmove⟩ := vertOK_spec (hall v v.isLt)
    refine ⟨autOf u hg hA, autOf_sq u hg hA, autOf_ne_one u hg hA hN, ?_, fun x hx => ?_⟩
    · exact Fin.ext hfix
    · intro e
      apply hmove x x.isLt ((graphOf_adj hg v x).mp hx)
      have := congrArg Fin.val e
      rwa [autOf_val] at this

/-! ### Edge involutive graphs -/

lemma edge_repr {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) :
    ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ e.val = s(i, j) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨a, b, h, he, rfl⟩
    · exact absurd h (G.ne_of_adj he)
    · exact ⟨b, a, h, he.symm, Sym2.eq_swap⟩

lemma edgeOK_spec {u : Word} {i j : ℕ} (h : edgeOK u i j = true) :
    autOK u (pk u i j) = true ∧ notId u (pk u i j) = true ∧ img u (pk u i j) i = j ∧
      img u (pk u i j) j = i := by
  unfold edgeOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma isEdge_iff {u : Word} (hg : graphOK u = true) (i j : Fin (nV u)) :
    isEdge u i j = true ↔ i < j ∧ (graphOf u).Adj i j := by
  unfold isEdge
  rw [Bool.and_eq_true, decide_eq_true_iff, graphOf_adj hg]
  rfl

lemma isEdge_inst {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (g : Fin n → Fin n → Equiv.Perm (Fin n)) (i j : Fin n) :
    isEdge (instWord G adj g) i j = true ↔ i < j ∧ G.Adj i j := by
  unfold isEdge
  rw [Bool.and_eq_true, decide_eq_true_iff, inst_adj, decide_eq_true_iff]
  rfl

lemma edgeOK_inst {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (g : Fin n → Fin n → Equiv.Perm (Fin n)) (i j : Fin n)
    (hmem : g i j ∈ GraphAut G) (hsq : g i j * g i j = 1) (hne : g i j ≠ 1)
    (hi : g i j i = j) (hj : g i j j = i) : edgeOK (instWord G adj g) i j = true := by
  unfold edgeOK
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨autOK_inst G adj g i j hmem hsq, notId_inst G adj g i j hne⟩, ?_⟩, ?_⟩
  · rw [inst_img, hi]
  · rw [inst_img, hj]

theorem eig_inNP : InNP eigLanguage := by
  refine ⟨Polynomial.X ^ 2, eigVerify, polyTime_of_tidy eig_pt, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨n, G, adj, rfl, hG⟩
    classical
    choose f hf using hG
    let g : Fin n → Fin n → Equiv.Perm (Fin n) := fun i j =>
      if h : G.Adj i j then (f ⟨s(i, j), h⟩).val else 1
    refine ⟨certOf n (tableOf g), cert_bound G adj g, ?_⟩
    change eigVerify (instWord G adj g) = true
    unfold eigVerify
    rw [inst_graphOK, Bool.true_and]
    simp only [allBelow, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    rw [inst_nV]
    intro i hi j hj
    by_cases he : isEdge (instWord G adj g) (⟨i, hi⟩ : Fin n) (⟨j, hj⟩ : Fin n) = true
    · right
      have hadj := ((isEdge_inst G adj g _ _).mp he).2
      have hgv : g ⟨i, hi⟩ ⟨j, hj⟩ = (f ⟨s(⟨i, hi⟩, ⟨j, hj⟩), hadj⟩).val := dif_pos hadj
      obtain ⟨hsq, hne, hsw⟩ := hf ⟨s(⟨i, hi⟩, ⟨j, hj⟩), hadj⟩
      obtain ⟨h1, h2⟩ := hsw ⟨i, hi⟩ ⟨j, hj⟩ rfl
      exact edgeOK_inst G adj g ⟨i, hi⟩ ⟨j, hj⟩ (by rw [hgv]; exact (f _).property)
        (by rw [hgv]; exact congrArg Subtype.val hsq)
        (by rw [hgv]; exact fun h => hne (Subtype.ext h)) (by rw [hgv]; exact h1)
        (by rw [hgv]; exact h2)
    · left
      simpa using he
  · rintro ⟨cert, -, hv⟩
    set u := frame w ++ cert
    have hvu : eigVerify u = true := hv
    unfold eigVerify at hvu
    rw [Bool.and_eq_true] at hvu
    obtain ⟨hg, hall⟩ := hvu
    simp only [allBelow, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hall
    have hw : w = graphWord (graphOf u) (graphOf_dec u) := by
      rw [← wPart_eq_graphWord hg, wPart_frame]
    refine ⟨nV u, graphOf u, graphOf_dec u, hw, fun e => ?_⟩
    obtain ⟨i, j, hij, hadj, he⟩ := edge_repr e
    have hok : edgeOK u i j = true := by
      rcases hall i i.isLt j j.isLt with h | h
      · exact absurd ((isEdge_iff hg i j).mpr ⟨hij, hadj⟩) (by rw [h]; decide)
      · exact h
    obtain ⟨hA, hN, hi, hj⟩ := edgeOK_spec hok
    refine ⟨autOf u hg hA, autOf_sq u hg hA, autOf_ne_one u hg hA hN, fun x y hxy => ?_⟩
    rw [he, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Fin.ext hi, Fin.ext hj⟩
    · exact ⟨Fin.ext hj, Fin.ext hi⟩

end RSGPaper.NP


-- ===== Work_NPKey =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition

variable {n : ℕ}

def lo (e : Sym2 (Fin n)) : Fin n := Sym2.lift ⟨fun a b => min a b, fun a b => min_comm a b⟩ e
def hi (e : Sym2 (Fin n)) : Fin n := Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩ e

@[simp] lemma lo_mk (a b : Fin n) : lo s(a, b) = min a b := rfl
@[simp] lemma hi_mk (a b : Fin n) : hi s(a, b) = max a b := rfl

variable {G : SimpleGraph (Fin n)}

def key : Index G → Fin n × Fin n
  | .inl v => (v, v)
  | .inr e => (lo e.val, hi e.val)

lemma act_inl (f : GraphAut G) (v : Fin n) : act G f (.inl v) = .inl (f.val v) := rfl

lemma act_inr_val (f : GraphAut G) (e : G.edgeSet) :
    ∃ e' : G.edgeSet, act G f (.inr e) = .inr e' ∧ e'.val = Sym2.map f.val e.val :=
  ⟨_, rfl, rfl⟩

lemma minmax_map (f : Fin n → Fin n) (x y : Fin n) :
    min (f (min x y)) (f (max x y)) = min (f x) (f y) ∧
      max (f (min x y)) (f (max x y)) = max (f x) (f y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨rfl, rfl⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨min_comm _ _, max_comm _ _⟩

lemma key_act (f : GraphAut G) (b : Index G) :
    key (act G f b) = (min (f.val (key b).1) (f.val (key b).2),
      max (f.val (key b).1) (f.val (key b).2)) := by
  cases b with
  | inl v => simp [key, act_inl]
  | inr e =>
    obtain ⟨e', h1, h2⟩ := act_inr_val f e
    rw [h1]
    simp only [key]
    obtain ⟨e, he⟩ := e
    simp only at h2 ⊢
    rw [h2]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_pair_eq, lo_mk, hi_mk]
      obtain ⟨h3, h4⟩ := minmax_map f.val x y
      rw [h3, h4]

lemma key_valid (b : Index G) :
    (key b).1 = (key b).2 ∨ ((key b).1 < (key b).2 ∧ G.Adj (key b).1 (key b).2) := by
  cases b with
  | inl v => left; rfl
  | inr e =>
    right
    obtain ⟨e, he⟩ := e
    simp only [key]
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [lo_mk, hi_mk]
      rcases lt_trichotomy x y with h | h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h, he⟩
      · exact absurd h (G.ne_of_adj he)
      · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h, he.symm⟩

lemma key_inr_val (e : G.edgeSet) : e.val = s((key (.inr e : Index G)).1, (key (.inr e : Index G)).2) := by
  obtain ⟨e, he⟩ := e
  simp only [key]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [lo_mk, hi_mk]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- The index with a given valid key. -/
def idx (i j : Fin n) (h : i = j ∨ (i < j ∧ G.Adj i j)) : Index G :=
  if hij : i = j then .inl i else .inr ⟨s(i, j), (h.resolve_left hij).2⟩

lemma key_idx (i j : Fin n) (h : i = j ∨ (i < j ∧ G.Adj i j)) : key (idx i j h : Index G) = (i, j) := by
  unfold idx
  split_ifs with hij
  · subst hij; rfl
  · have hlt := (h.resolve_left hij).1
    simp [key, min_eq_left hlt.le, max_eq_right hlt.le]

lemma key_inj {a b : Index G} (h : key a = key b) : a = b := by
  cases a with
  | inl v =>
    cases b with
    | inl w => simp only [key, Prod.mk.injEq] at h; rw [h.1]
    | inr e =>
      exfalso
      have hv := key_valid (.inr e : Index G)
      simp only [key, Prod.mk.injEq] at h hv
      rcases hv with h1 | h1
      · obtain ⟨e, he⟩ := e
        simp only at h h1
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [lo_mk, hi_mk] at h1
          rcases le_total x y with hxy | hxy
          · rw [min_eq_left hxy, max_eq_right hxy] at h1; exact G.ne_of_adj he h1
          · rw [min_eq_right hxy, max_eq_left hxy] at h1; exact G.ne_of_adj he h1.symm
      · rw [← h.1, ← h.2] at h1; exact lt_irrefl _ h1.1
  | inr e =>
    cases b with
    | inl w =>
      exfalso
      have hv := key_valid (.inr e : Index G)
      simp only [key, Prod.mk.injEq] at h hv
      rcases hv with h1 | h1
      · obtain ⟨e, he⟩ := e
        simp only at h h1
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [lo_mk, hi_mk] at h1
          rcases le_total x y with hxy | hxy
          · rw [min_eq_left hxy, max_eq_right hxy] at h1; exact G.ne_of_adj he h1
          · rw [min_eq_right hxy, max_eq_left hxy] at h1; exact G.ne_of_adj he h1.symm
      · rw [h.1, h.2] at h1; exact lt_irrefl _ h1.1
    | inr e' =>
      congr 1
      apply Subtype.ext
      rw [key_inr_val e, key_inr_val e', h]

lemma idx_key (a : Index G) : idx (key a).1 (key a).2 (key_valid a) = a :=
  key_inj (key_idx _ _ _)

end RSGPaper.NP


-- ===== Work_NPRsg =====

set_option autoImplicit false

namespace RSGPaper.NP

open RSGRecognition

lemma validIdx_iff {u : Word} (hg : graphOK u = true) (i j : Fin (nV u)) :
    validIdx u i j = true ↔ i = j ∨ (i < j ∧ (graphOf u).Adj i j) := by
  unfold validIdx
  rw [Bool.or_eq_true, isEdge_iff hg, beq_iff_eq, Fin.val_inj]

lemma validIdx_inst {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (g : Fin n → Fin n → Equiv.Perm (Fin n)) (i j : Fin n) :
    validIdx (instWord G adj g) i j = true ↔ i = j ∨ (i < j ∧ G.Adj i j) := by
  unfold validIdx
  rw [Bool.or_eq_true, isEdge_inst, beq_iff_eq, Fin.val_inj]

lemma loos_spec {u : Word} {a1 a2 b1 b2 : ℕ} (h : loos u a1 a2 b1 b2 = true) :
    ∀ x < nV u, img u (pk u (min (img u (pk u a1 a2) b1) (img u (pk u a1 a2) b2))
      (max (img u (pk u a1 a2) b1) (img u (pk u a1 a2) b2))) (img u (pk u a1 a2) x) =
    img u (pk u a1 a2) (img u (pk u b1 b2) x) := by
  unfold loos at h
  simpa [allBelow, List.all_eq_true, List.mem_range] using h

theorem rsg_inNP : InNP rsgLanguage := by
  refine ⟨Polynomial.X ^ 2, rsgVerify, polyTime_of_tidy rsg_pt, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨n, G, adj, rfl, σ, hval, hloos⟩
    classical
    let g : Fin n → Fin n → Equiv.Perm (Fin n) := fun i j =>
      if h : i = j ∨ (i < j ∧ G.Adj i j) then (σ (idx i j h)).val else 1
    have hg_idx : ∀ i j h, g i j = (σ (idx i j h)).val := fun i j h => dif_pos h
    have hg_key : ∀ c : Index G, g (key c).1 (key c).2 = (σ c).val := fun c => by
      rw [hg_idx _ _ (key_valid c), idx_key]
    refine ⟨certOf n (tableOf g), cert_bound G adj g, ?_⟩
    change rsgVerify (instWord G adj g) = true
    set u := instWord G adj g
    have himg : ∀ c : Index G, ∀ x : Fin n,
        img u (pk u (key c).1 (key c).2) x = ((σ c).val x).val := fun c x => by
      rw [inst_img, hg_key]
    unfold rsgVerify
    rw [inst_graphOK, Bool.true_and, Bool.and_eq_true]
    simp only [allBelow, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true]
    rw [inst_nV]
    constructor
    · intro i hi j hj
      by_cases hv : validIdx u (⟨i, hi⟩ : Fin n) (⟨j, hj⟩ : Fin n) = true
      · right
        have hv' := (validIdx_inst G adj g _ _).mp hv
        by_cases hij : i = j
        · subst hij
          have hidx : idx (G := G) ⟨i, hi⟩ ⟨i, hi⟩ hv' = .inl ⟨i, hi⟩ := dif_pos rfl
          have hgv : g ⟨i, hi⟩ ⟨i, hi⟩ = (σ (.inl ⟨i, hi⟩)).val := by rw [hg_idx _ _ hv', hidx]
          obtain ⟨hsq, hne, hfix, hmove⟩ := hval (.inl ⟨i, hi⟩)
          refine ⟨Or.inr ?_, Or.inl (by simp)⟩
          unfold vertOK
          simp only [Bool.and_eq_true, beq_iff_eq, allBelow, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          rw [inst_nV]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun x hx => ?_⟩
          · apply autOK_inst G adj g ⟨i, hi⟩ ⟨i, hi⟩
            · rw [hgv]; exact (σ _).property
            · rw [hgv]; exact congrArg Subtype.val hsq
          · apply notId_inst G adj g ⟨i, hi⟩ ⟨i, hi⟩
            rw [hgv]; exact fun h => hne (Subtype.ext h)
          · have := inst_img G adj g ⟨i, hi⟩ ⟨i, hi⟩ ⟨i, hi⟩
            simp only at this
            rw [this, hgv, hfix]
          · have h2 := inst_img G adj g ⟨i, hi⟩ ⟨i, hi⟩ ⟨x, hx⟩
            simp only at h2
            rw [h2, inst_adj G adj g ⟨i, hi⟩ ⟨x, hx⟩, hgv]
            by_cases hadj : G.Adj ⟨i, hi⟩ ⟨x, hx⟩
            · right; intro e; exact hmove _ hadj (Fin.ext e)
            · left; simpa using hadj
        · have hlt := hv'.resolve_left (fun h => hij (congrArg Fin.val h))
          have hidx : idx (G := G) ⟨i, hi⟩ ⟨j, hj⟩ hv' = .inr ⟨s(⟨i, hi⟩, ⟨j, hj⟩), hlt.2⟩ :=
            dif_neg (fun h => hij (congrArg Fin.val h))
          have hgv : g ⟨i, hi⟩ ⟨j, hj⟩ = (σ (.inr ⟨s(⟨i, hi⟩, ⟨j, hj⟩), hlt.2⟩)).val := by
            rw [hg_idx _ _ hv', hidx]
          obtain ⟨hsq, hne, hsw⟩ := hval (.inr ⟨s(⟨i, hi⟩, ⟨j, hj⟩), hlt.2⟩)
          obtain ⟨h1, h2⟩ := hsw ⟨i, hi⟩ ⟨j, hj⟩ rfl
          refine ⟨Or.inl (by simpa using hij), Or.inr ?_⟩
          exact edgeOK_inst G adj g ⟨i, hi⟩ ⟨j, hj⟩ (by rw [hgv]; exact (σ _).property)
            (by rw [hgv]; exact congrArg Subtype.val hsq)
            (by rw [hgv]; exact fun h => hne (Subtype.ext h)) (by rw [hgv]; exact h1)
            (by rw [hgv]; exact h2)
      · left; simpa using hv
    · intro a1 ha1 a2 ha2
      by_cases hva : validIdx u (⟨a1, ha1⟩ : Fin n) (⟨a2, ha2⟩ : Fin n) = true
      · right
        intro b1 hb1 b2 hb2
        by_cases hvb : validIdx u (⟨b1, hb1⟩ : Fin n) (⟨b2, hb2⟩ : Fin n) = true
        · right
          set A : Index G := idx ⟨a1, ha1⟩ ⟨a2, ha2⟩ ((validIdx_inst G adj g _ _).mp hva)
          set B : Index G := idx ⟨b1, hb1⟩ ⟨b2, hb2⟩ ((validIdx_inst G adj g _ _).mp hvb)
          have hkA : key A = (⟨a1, ha1⟩, ⟨a2, ha2⟩) := key_idx _ _ _
          have hkB : key B = (⟨b1, hb1⟩, ⟨b2, hb2⟩) := key_idx _ _ _
          have hiA : ∀ x : Fin n, img u (pk u a1 a2) x = ((σ A).val x).val := fun x => by
            have := himg A x; rw [hkA] at this; exact this
          have hiB : ∀ x : Fin n, img u (pk u b1 b2) x = ((σ B).val x).val := fun x => by
            have := himg B x; rw [hkB] at this; exact this
          have hkAB := key_act (σ A) B
          rw [hkB] at hkAB
          simp only at hkAB
          unfold loos
          simp only [allBelow, List.all_eq_true, List.mem_range, beq_iff_eq]
          rw [inst_nV]
          intro x hx
          have e1 : img u (pk u a1 a2) b1 = ((σ A).val ⟨b1, hb1⟩).val := hiA ⟨b1, hb1⟩
          have e2 : img u (pk u a1 a2) b2 = ((σ A).val ⟨b2, hb2⟩).val := hiA ⟨b2, hb2⟩
          rw [e1, e2, ← Fin.coe_min, ← Fin.coe_max]
          have hk' : (min ((σ A).val ⟨b1, hb1⟩) ((σ A).val ⟨b2, hb2⟩),
              max ((σ A).val ⟨b1, hb1⟩) ((σ A).val ⟨b2, hb2⟩)) = key (act G (σ A) B) := hkAB.symm
          have h3 := himg (act G (σ A) B) ((σ A).val ⟨x, hx⟩)
          rw [← hk'] at h3
          simp only at h3
          rw [hiA ⟨x, hx⟩, h3, hiB ⟨x, hx⟩, hiA ((σ B).val ⟨x, hx⟩)]
          have h4 := congrArg (fun f : GraphAut G => (f.val ⟨x, hx⟩).val) (hloos A B)
          simpa using h4
        · left; simpa using hvb
      · left; simpa using hva
  · rintro ⟨cert, -, hv⟩
    set u := frame w ++ cert
    have hvu : rsgVerify u = true := hv
    unfold rsgVerify at hvu
    rw [Bool.and_eq_true, Bool.and_eq_true] at hvu
    obtain ⟨⟨hg, hV⟩, hL⟩ := hvu
    simp only [allBelow, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true] at hV hL
    have hw : w = graphWord (graphOf u) (graphOf_dec u) := by
      rw [← wPart_eq_graphWord hg, wPart_frame]
    refine ⟨nV u, graphOf u, graphOf_dec u, hw, ?_⟩
    have hkv : ∀ c : Index (graphOf u),
        validIdx u ((key c).1 : ℕ) ((key c).2 : ℕ) = true := fun c =>
      (validIdx_iff hg _ _).mpr (key_valid c)
    have hpart : ∀ c : Index (graphOf u),
        (¬ (((key c).1 : ℕ) == (key c).2) = true ∨ vertOK u (key c).1 = true) ∧
        ((((key c).1 : ℕ) == (key c).2) = true ∨ edgeOK u (key c).1 (key c).2 = true) := fun c => by
      rcases hV _ (key c).1.isLt _ (key c).2.isLt with h | h
      · rw [hkv c] at h; exact absurd h (by decide)
      · simpa using h
    have hA : ∀ c : Index (graphOf u), autOK u (pk u (key c).1 (key c).2) = true := fun c => by
      rcases key_valid c with h | h
      · have := ((hpart c).1.resolve_left (by simp [h]))
        have hv := (vertOK_spec this).1
        rw [← h]; exact hv
      · have hne : ¬ (((key c).1 : ℕ) == (key c).2) = true := by
          simp only [beq_iff_eq]; exact fun e => (Fin.ne_of_lt h.1) (Fin.ext e)
        exact (edgeOK_spec ((hpart c).2.resolve_left hne)).1
    let σ : Index (graphOf u) → GraphAut (graphOf u) := fun c => autOf u hg (hA c)
    have hσ : ∀ c x, ((σ c).val x).val = img u (pk u (key c).1 (key c).2) x := fun _ _ => rfl
    refine ⟨σ, fun c => ?_, fun a b => ?_⟩
    · refine ⟨autOf_sq u hg (hA c), ?_⟩
      cases c with
      | inl v =>
        have hvert := (hpart (.inl v)).1.resolve_left (by simp [key])
        obtain ⟨-, hN, hfix, hmove⟩ := vertOK_spec hvert
        refine ⟨autOf_ne_one u hg (hA _) hN, Fin.ext hfix, fun x hx e => ?_⟩
        apply hmove x x.isLt ((graphOf_adj hg v x).mp hx)
        have := congrArg Fin.val e
        exact this
      | inr e =>
        have hv := key_valid (.inr e : Index (graphOf u))
        have hlt := hv.resolve_left (fun h => by
          obtain ⟨e, he⟩ := e
          have := key_inr_val (G := graphOf u) ⟨e, he⟩
          rw [h] at this
          have he' : (⟨e, he⟩ : (graphOf u).edgeSet).val ∈ (graphOf u).edgeSet := he
          rw [this, SimpleGraph.mem_edgeSet] at he'
          exact (graphOf u).loopless.irrefl _ he')
        have hne : ¬ ((((key (.inr e : Index (graphOf u))).1 : ℕ) ==
            (key (.inr e : Index (graphOf u))).2) = true) := by
          simp only [beq_iff_eq]; exact fun h => (Fin.ne_of_lt hlt.1) (Fin.ext h)
        obtain ⟨-, hN, hi, hj⟩ := edgeOK_spec ((hpart (.inr e)).2.resolve_left hne)
        refine ⟨autOf_ne_one u hg (hA _) hN, fun x y hxy => ?_⟩
        rw [key_inr_val e, Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Fin.ext hi, Fin.ext hj⟩
        · exact ⟨Fin.ext hj, Fin.ext hi⟩
    · apply Subtype.ext
      ext x
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
      rw [hσ, hσ, hσ, hσ, key_act]
      have hl := hL _ (key a).1.isLt _ (key a).2.isLt
      rw [hkv a] at hl
      have hl' := hl.resolve_left (by decide) _ (key b).1.isLt _ (key b).2.isLt
      rw [hkv b] at hl'
      have hlo := loos_spec (hl'.resolve_left (by decide)) x x.isLt
      simp only [Fin.coe_min, Fin.coe_max]
      rw [← hσ a (key b).1, ← hσ a (key b).2] at hlo
      exact hlo

end RSGPaper.NP

open RSGRecognition RSGPaper in
theorem solution : InNP vigLanguage ∧ InNP eigLanguage ∧ InNP rsgLanguage :=
  ⟨RSGPaper.NP.vig_inNP, RSGPaper.NP.eig_inNP, RSGPaper.NP.rsg_inNP⟩
