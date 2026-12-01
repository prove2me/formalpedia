-- Prove2me | solution 1 for PPADSIS.SubexpSIS.searchRTC_polyTime_sized
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-11-30T20:36:38.462154+00:00
-- url     : https://prove2.me/submissions/4838a8f9-e1fe-4d9b-9dd4-7a17396d4c4e

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_9d.hex_64.Def_PPADSIS_SubexpSIS_SearchRTC
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn

namespace PPADSIS.SubexpSIS.ChildB
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-! ### Bridges between word programs and `Poly` -/

theorem poly_of_word {f : List Bool → List Bool} (P : PolyProgram id id f) : Poly f :=
  ⟨((BooleanLists.unpackProgram.comp P).comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩

noncomputable def wordProgram {f : List Bool → List Bool} (h : Poly f) : PolyProgram id id f :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr _
    (fun _ => rfl)

theorem ptc_of_poly {M : List Bool → List Bool} (h : Poly M) :
    QAlgorithms.Complexity.PolyTimeComputable M := ⟨(wordProgram h).stock⟩

/-! ### Primitive `Poly` facts -/

theorem take_poly : Poly (fun x : List Bool × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake encodeBool false⟩
theorem drop_poly : Poly (fun x : List Bool × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop encodeBool false⟩
theorem value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := ⟨PolyProgram.natAsList⟩

/-! ### Self-delimited fields -/

/-- Contents of the leading self-delimited field. -/
def unq (w : List Bool) : List Bool := (WordTransducer.projecting false).run none w
/-- What follows the leading self-delimited field. -/
def skq (w : List Bool) : List Bool := (WordTransducer.projecting true).run none w

theorem unq_poly : Poly unq := poly_of_word (WordTransducer.projecting false).program
theorem skq_poly : Poly skq := poly_of_word (WordTransducer.projecting true).program

theorem encNat_eq_quote (a : ℕ) : encNat a = quote a.bits := by
  unfold encNat
  induction a.bits with
  | nil => rfl
  | cons b bs ih => simp [quote, ← ih]

theorem unq_encNat (a : ℕ) (r : List Bool) : unq (encNat a ++ r) = a.bits := by
  simpa [unq, encNat_eq_quote] using WordTransducer.projecting_pair false a.bits r

theorem skq_encNat (a : ℕ) (r : List Bool) : skq (encNat a ++ r) = r := by
  simpa [skq, encNat_eq_quote] using WordTransducer.projecting_pair true a.bits r

/-! ### Checkpoint: the first parsing step -/

/-- `n` from the unary prefix. -/
def readN (w : List Bool) : ℕ := w.findIdx (fun b => !b)
/-- The circuit description after `1^n 0`. -/
def body (w : List Bool) : List Bool := w.drop (readN w + 1)

theorem readN_poly : Poly readN := by
  unfold readN
  exact Poly.list_findIdx (f := fun (_ : List Bool) (b : Bool) => !b) (as := id)
    (Poly.comp Poly.bool_not Poly.snd) Poly.identity

theorem body_poly : Poly body := by
  unfold body
  exact Poly.comp drop_poly (Poly.pair Poly.identity
    (Poly.comp Poly.nat_add (Poly.pair readN_poly (Automatic.Poly.const 1))))

theorem readN_input (n : ℕ) (r : List Bool) : readN (List.replicate n true ++ false :: r) = n := by
  unfold readN
  induction n with
  | zero => simp [List.findIdx_cons]
  | succ k ih => simpa [List.replicate_succ, List.findIdx_cons] using ih

theorem body_input (n : ℕ) (r : List Bool) : body (List.replicate n true ++ false :: r) = r := by
  simp [body, readN_input, List.drop_append, List.length_replicate]

/-- Checkpoint: from the padded code, the first field read is `encNat φ.nIn`'s contents and the
rest is the remaining description. -/
example (φ : Circuit) :
    unq (body (unary φ.nIn ++ false :: φ.enc)) = φ.nIn.bits ∧
    Word.value (unq (body (unary φ.nIn ++ false :: φ.enc))) = φ.nIn := by
  have hb : body (unary φ.nIn ++ false :: φ.enc) = φ.enc := body_input _ _
  rw [hb]
  have : unq φ.enc = φ.nIn.bits := by
    simp only [Circuit.enc, List.append_assoc]; exact unq_encNat _ _
  exact ⟨this, by rw [this, Word.value_bits]⟩



/-! ### Compositional `Poly` lemmas -/

section Comp
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem app_c [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)
theorem add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem len_c [Inhabited β] {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).length) :=
  Poly.comp Poly.list_length hf
theorem range_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := f) Poly.list_indices hf
theorem take_c {f : α → List Bool} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => (f x).take (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => x.1.take x.2) (g := fun x => (f x, g x)) take_poly (Poly.pair hf hg)
theorem const_c (b : β) : Poly (fun _ : α => b) := Automatic.Poly.const b

theorem encNat_poly : Poly encNat := by
  unfold encNat
  refine app_c ?_ (const_c _)
  exact Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (as := Nat.bits)
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (true, [p.2]))
      Poly.list_cons (Poly.pair (const_c true)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (p.2, []))
        Poly.list_cons (Poly.pair Poly.snd (const_c []))))) bits_poly
theorem encNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) := Poly.comp encNat_poly hf

end Comp

/-! ### Skipping the gate block -/

/-- Drop one gate code: a two-bit tag, then one bit (`const`), one field (`not`) or two
fields (`and`, `or`). -/
def dropGate (w : List Bool) : List Bool :=
  if w[0]?.getD false then skq (skq (w.drop 2))
  else if w[1]?.getD false then skq (w.drop 2) else w.drop 3

theorem dropGate_poly : Poly dropGate := by
  unfold dropGate
  have d2 : Poly (fun w : List Bool => w.drop 2) :=
    Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) (g := fun w => (w, 2)) drop_poly (Poly.pair Poly.identity (const_c 2))
  have d3 : Poly (fun w : List Bool => w.drop 3) :=
    Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) (g := fun w => (w, 3)) drop_poly (Poly.pair Poly.identity (const_c 3))
  refine Poly.ite (Poly.list_getD_comp false Poly.identity (const_c 0))
    (Poly.comp skq_poly (Poly.comp skq_poly d2)) ?_
  exact Poly.ite (Poly.list_getD_comp false Poly.identity (const_c 1)) (Poly.comp skq_poly d2) d3

theorem run_suffix : ∀ (q : Option Bool) (xs : List Bool),
    ∃ k, (WordTransducer.projecting true).run q xs = xs.drop k := by
  intro q xs
  induction xs generalizing q with
  | nil => exact ⟨0, by cases q <;> rfl⟩
  | cons b xs ih =>
    rcases q with _ | _ | _
    · obtain ⟨k, hk⟩ := ih (some (!b)); exact ⟨k + 1, by simpa [Transducer.run, WordTransducer.projecting] using hk⟩
    · obtain ⟨k, hk⟩ := ih none; exact ⟨k + 1, by simpa [Transducer.run, WordTransducer.projecting] using hk⟩
    · exact ⟨0, by simpa using WordTransducer.projecting_done true (b :: xs)⟩

theorem skq_length (w : List Bool) : (skq w).length ≤ w.length := by
  obtain ⟨k, hk⟩ := run_suffix none w
  simp [skq, hk]

theorem dropGate_length (w : List Bool) : (dropGate w).length ≤ w.length := by
  unfold dropGate
  split_ifs
  · exact (skq_length _).trans ((skq_length _).trans (by simp))
  · exact (skq_length _).trans (by simp)
  · simp

theorem dropGate_enc (gt : Gate) (r : List Bool) : dropGate (gt.enc ++ r) = r := by
  cases gt with
  | const b => simp [dropGate, Gate.enc]
  | not i => simp [dropGate, Gate.enc, skq_encNat]
  | and i j => simp [dropGate, Gate.enc, skq_encNat]
  | or i j => simp [dropGate, Gate.enc, skq_encNat]

/-- Skip `g` gate codes (at most `|r|` of them). -/
def skipGates (x : List Bool × ℕ) : List Bool := (x.1.take x.2).foldl (fun acc _ => dropGate acc) x.1

theorem skipGates_poly : Poly skipGates := by
  unfold skipGates
  refine FptBridge.poly_foldl_grow (op := fun (_ : List Bool × ℕ) (acc : List Bool) (_ : Bool) => dropGate acc)
    (Poly.comp dropGate_poly (Poly.comp Poly.fst Poly.snd))
    take_poly Poly.fst 0 0 ?_
  intro a g b
  change (encodeList encodeBool (dropGate g)).length ≤ (encodeList encodeBool g).length + _ + _
  rw [BooleanLists.length, BooleanLists.length]
  have := dropGate_length g
  simp; omega

theorem foldl_dropGate : ∀ (gs : List Gate) (xs : List Bool) (r : List Bool), xs.length = gs.length →
    xs.foldl (fun acc _ => dropGate acc) (gs.flatMap Gate.enc ++ r) = r
  | [], [], r, _ => by simp
  | g :: gs, _ :: xs, r, h => by
      simp only [List.flatMap_cons, List.foldl_cons, List.append_assoc, dropGate_enc]
      exact foldl_dropGate gs xs r (by simpa using h)

theorem gate_enc_pos (gt : Gate) : 1 ≤ gt.enc.length := by cases gt <;> simp [Gate.enc]

theorem flatMap_enc_length (gs : List Gate) : gs.length ≤ (gs.flatMap Gate.enc).length := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [List.length_flatMap] at *; have := gate_enc_pos g; omega

theorem skipGates_spec (gs : List Gate) (r : List Bool) :
    skipGates (gs.flatMap Gate.enc ++ r, gs.length) = r := by
  unfold skipGates
  apply foldl_dropGate
  have := flatMap_enc_length gs
  simp only [List.length_take, List.length_append]; omega


/-! ### Parsing -/

def cut (x : List Bool) : List Bool := x.take (x.length - (skq x).length)

theorem cut_encNat (a : ℕ) (r : List Bool) : cut (encNat a ++ r) = encNat a := by
  simp [cut, skq_encNat]

def r1 (w : List Bool) : List Bool := skq (body w)
def gN (w : List Bool) : ℕ := Word.value (unq (r1 w))
def r2 (w : List Bool) : List Bool := skq (r1 w)
def r3 (w : List Bool) : List Bool := skipGates (r2 w, gN w)
def gBlk (w : List Bool) : List Bool := (r2 w).take ((r2 w).length - (r3 w).length)
def wCode (w : List Bool) : List Bool :=
  if Word.value (unq (r3 w)) = 0 then [false] else cut (skq (r3 w))
def parse (w : List Bool) : (List Bool × ℕ) × (List Bool × List Bool) :=
  ((w.take (readN w), gN w), (gBlk w, wCode w))

open SearchRTC in
theorem parse_input (φ : Circuit) :
    parse (unary φ.nIn ++ false :: φ.enc) =
      ((unary φ.nIn, φ.gates.length), (φ.gates.flatMap Gate.enc, encNat (outWire φ))) := by
  set w := unary φ.nIn ++ false :: φ.enc with hw
  have hb : body w = φ.enc := body_input _ _
  have h1 : r1 w = encNat φ.gates.length ++ φ.gates.flatMap Gate.enc ++
      encNat φ.outs.length ++ φ.outs.flatMap encNat := by
    simp only [r1, hb, Circuit.enc, List.append_assoc, skq_encNat]
  have hg : gN w = φ.gates.length := by
    simp only [gN, h1, List.append_assoc, unq_encNat, Word.value_bits]
  have h2 : r2 w = φ.gates.flatMap Gate.enc ++ (encNat φ.outs.length ++ φ.outs.flatMap encNat) := by
    simp only [r2, h1, List.append_assoc, skq_encNat]
  have h3 : r3 w = encNat φ.outs.length ++ φ.outs.flatMap encNat := by
    simp only [r3, h2, hg, skipGates_spec]
  have hG : gBlk w = φ.gates.flatMap Gate.enc := by
    simp only [gBlk, h2, h3]; simp
  have hW : wCode w = encNat (outWire φ) := by
    unfold wCode
    rw [h3, unq_encNat, Word.value_bits, skq_encNat]
    unfold outWire
    cases ho : φ.outs with
    | nil => simp [encNat]
    | cons x xs => simp [List.flatMap_cons, cut_encNat]
  have hn : w.take (readN w) = unary φ.nIn := by
    simp [hw, unary, readN_input]
  simp only [parse, hn, hg, hG, hW]

/-! ### Rendering -/

def combPart (u : List Bool) : List Bool := (combC u.length).enc
  where combC := SearchRTC.combC

def render (x : (List Bool × ℕ) × (List Bool × List Bool)) : List Bool :=
  encNat x.1.1.length ++
    ((encNat x.1.1.length ++ (encNat (x.1.2 + x.1.1.length) ++ (x.2.1 ++
      ((List.range x.1.1.length).flatMap (fun i => [true, false] ++ (x.2.2 ++ encNat i)) ++
      (encNat (x.1.1.length + 1) ++ (x.2.2 ++
      (List.range x.1.1.length).flatMap (fun i => encNat (x.1.1.length + x.1.2 + i)))))))) ++
    (encNat x.1.1.length ++ (List.range x.1.1.length).flatMap (fun _ => combPart x.1.1)))

theorem flatMap_replicate_eq {β γ : Type} (n : ℕ) (c : β) (f : β → List γ) :
    (List.replicate n c).flatMap f = (List.range n).flatMap (fun _ => f c) := by
  simp [List.flatMap, List.map_replicate, List.map_const']

open SearchRTC in
theorem render_input (φ : Circuit) :
    render ((unary φ.nIn, φ.gates.length), (φ.gates.flatMap Gate.enc, encNat (outWire φ))) =
      (searchRTC φ).enc := by
  simp only [render, combPart, combPart.combC, unary, List.length_replicate, searchRTC, RTC.enc,
    flatMap_replicate_eq]
  simp [leafC, Circuit.enc, List.flatMap_append, List.flatMap_map, Gate.enc, List.append_assoc]

def M (w : List Bool) : List Bool := render (parse w)

theorem M_input (φ : Circuit) : M (unary φ.nIn ++ false :: φ.enc) = (searchRTC φ).enc := by
  rw [M, parse_input, render_input]


/-! ### Polynomial time of the parser -/

theorem cut_poly : Poly cut := by
  unfold cut
  exact take_c Poly.identity (sub_c (len_c Poly.identity) (len_c skq_poly))
theorem r1_poly : Poly r1 := by unfold r1; exact Poly.comp skq_poly body_poly
theorem gN_poly : Poly gN := by unfold gN; exact Poly.comp value_poly (Poly.comp unq_poly r1_poly)
theorem r2_poly : Poly r2 := by unfold r2; exact Poly.comp skq_poly r1_poly
theorem r3_poly : Poly r3 :=
  Poly.comp (f := skipGates) (g := fun w => (r2 w, gN w)) skipGates_poly (Poly.pair r2_poly gN_poly)
theorem gBlk_poly : Poly gBlk := by
  unfold gBlk
  exact take_c r2_poly (sub_c (len_c r2_poly) (len_c r3_poly))
theorem wCode_poly : Poly wCode := by
  unfold wCode
  exact Poly.ite_prop
    (Poly.nat_eq_comp (Poly.comp value_poly (Poly.comp unq_poly r3_poly)) (const_c 0))
    (const_c _) (Poly.comp cut_poly (Poly.comp skq_poly r3_poly))
theorem parse_poly : Poly parse := by
  unfold parse
  exact Poly.pair (Poly.pair (take_c Poly.identity readN_poly) gN_poly)
    (Poly.pair gBlk_poly wCode_poly)

/-! ### Polynomial time of the renderer -/

theorem gate_poly : Poly (fun p : ℕ × ℕ => (SearchRTC.combGate p.1 p.2).enc) := by
  have e : (fun p : ℕ × ℕ => (SearchRTC.combGate p.1 p.2).enc) = fun p =>
      if p.2 = 0 then [false, true] ++ encNat 0
      else if p.2 = 1 then [true, true] ++ (encNat 0 ++ encNat (p.1 + 1))
      else if p.2 < p.1 + 2 then [true, false] ++ (encNat (2 * p.1 + 2) ++ encNat (p.1 + p.2))
      else [true, true] ++ (encNat (p.2 - p.1 - 1) ++ encNat (p.1 + 2 + p.2)) := by
    funext p; unfold SearchRTC.combGate; split_ifs <;> rfl
  rw [e]
  have h1 : Poly (fun p : ℕ × ℕ => p.1) := Poly.fst
  have h2 : Poly (fun p : ℕ × ℕ => p.2) := Poly.snd
  refine Poly.ite_prop (Poly.nat_eq_comp h2 (const_c 0)) (const_c _) ?_
  refine Poly.ite_prop (Poly.nat_eq_comp h2 (const_c 1))
    (app_c (const_c _) (app_c (const_c _) (encNat_c (add_c h1 (const_c 1))))) ?_
  refine Poly.ite_prop (Poly.nat_lt_comp h2 (add_c h1 (const_c 2)))
    (app_c (const_c _) (app_c (encNat_c (add_c (mul_c (const_c 2) h1) (const_c 2)))
      (encNat_c (add_c h1 h2)))) ?_
  exact app_c (const_c _) (app_c (encNat_c (sub_c (sub_c h2 h1) (const_c 1)))
    (encNat_c (add_c (add_c h1 (const_c 2)) h2)))

def combE (u : List Bool) : List Bool :=
  encNat (2 * u.length + 2) ++ (encNat (2 * u.length + 2) ++
    ((List.range (u ++ (u ++ [true, true])).length).flatMap
      (fun k => (SearchRTC.combGate u.length k).enc) ++
    (encNat (u.length + 1) ++ (encNat (2 * u.length + 3) ++
      (List.range u.length).flatMap (fun i => encNat (3 * u.length + 4 + i))))))

theorem combPart_eq (u : List Bool) : combPart u = combE u := by
  have hl : (u ++ (u ++ [true, true])).length = 2 * u.length + 2 := by simp; omega
  simp only [combPart, combPart.combC, combE, hl, SearchRTC.combC, Circuit.enc,
    List.length_map, List.length_range, List.flatMap_map, List.length_cons, List.flatMap_cons,
    List.append_assoc]

theorem combPart_poly : Poly combPart := by
  have e : combPart = combE := funext combPart_eq
  rw [e]; unfold combE
  have hn : Poly (fun u : List Bool => u.length) := len_c Poly.identity
  refine app_c (encNat_c (add_c (mul_c (const_c 2) hn) (const_c 2))) ?_
  refine app_c (encNat_c (add_c (mul_c (const_c 2) hn) (const_c 2))) ?_
  refine app_c ?_ ?_
  · refine Poly.list_flatMap (f := fun (u : List Bool) (k : ℕ) => (SearchRTC.combGate u.length k).enc)
      (as := fun u => List.range (u ++ (u ++ [true, true])).length) ?_ ?_
    · exact Poly.comp (f := fun p : ℕ × ℕ => (SearchRTC.combGate p.1 p.2).enc)
        (g := fun p : List Bool × ℕ => (p.1.length, p.2)) gate_poly
        (Poly.pair (len_c Poly.fst) Poly.snd)
    · exact range_c (app_c Poly.identity (app_c Poly.identity (const_c _)))
  refine app_c (encNat_c (add_c hn (const_c 1))) ?_
  refine app_c (encNat_c (add_c (mul_c (const_c 2) hn) (const_c 3))) ?_
  refine Poly.list_flatMap (f := fun (u : List Bool) (i : ℕ) => encNat (3 * u.length + 4 + i))
    (as := fun u => List.range u.length) ?_ (range_c Poly.identity)
  exact encNat_c (add_c (add_c (mul_c (const_c 3) (len_c Poly.fst)) (const_c 4)) Poly.snd)

abbrev X := (List Bool × ℕ) × (List Bool × List Bool)

theorem render_poly : Poly render := by
  unfold render
  have pu : Poly (fun x : X => x.1.1) := Poly.comp (f := Prod.fst) (g := Prod.fst) Poly.fst Poly.fst
  have pg : Poly (fun x : X => x.1.2) := Poly.comp (f := Prod.snd) (g := Prod.fst) Poly.snd Poly.fst
  have pG : Poly (fun x : X => x.2.1) := Poly.comp (f := Prod.fst) (g := Prod.snd) Poly.fst Poly.snd
  have pw : Poly (fun x : X => x.2.2) := Poly.comp (f := Prod.snd) (g := Prod.snd) Poly.snd Poly.snd
  have nl : Poly (fun x : X => x.1.1.length) := len_c pu
  have pu' : Poly (fun p : X × ℕ => p.1.1.1) := Poly.comp (f := fun x : X => x.1.1) (g := Prod.fst) pu Poly.fst
  have pg' : Poly (fun p : X × ℕ => p.1.1.2) := Poly.comp (f := fun x : X => x.1.2) (g := Prod.fst) pg Poly.fst
  have pw' : Poly (fun p : X × ℕ => p.1.2.2) := Poly.comp (f := fun x : X => x.2.2) (g := Prod.fst) pw Poly.fst
  refine app_c (encNat_c nl) (app_c ?_ (app_c (encNat_c nl) ?_))
  · refine app_c (encNat_c nl) (app_c (encNat_c (add_c pg nl)) (app_c pG (app_c ?_
      (app_c (encNat_c (add_c nl (const_c 1))) (app_c pw ?_)))))
    · exact Poly.list_flatMap (f := fun (x : X) (i : ℕ) => [true, false] ++ (x.2.2 ++ encNat i))
        (as := fun x => List.range x.1.1.length)
        (app_c (const_c _) (app_c pw' (encNat_c Poly.snd))) (range_c pu)
    · exact Poly.list_flatMap (f := fun (x : X) (i : ℕ) => encNat (x.1.1.length + x.1.2 + i))
        (as := fun x => List.range x.1.1.length)
        (encNat_c (add_c (add_c (len_c pu') pg') Poly.snd)) (range_c pu)
  · exact Poly.list_flatMap (f := fun (x : X) (_ : ℕ) => combPart x.1.1)
      (as := fun x => List.range x.1.1.length)
      (Poly.comp (f := combPart) (g := fun p : X × ℕ => p.1.1.1) combPart_poly pu') (range_c pu)

theorem M_poly : Poly M := Poly.comp (f := render) (g := parse) render_poly parse_poly

end PPADSIS.SubexpSIS.ChildB

open PPADSIS.SubexpSIS in
theorem solution : PPSLattice.PolyTimeOn (fun φ : Circuit => unary φ.nIn ++ false :: φ.enc)
    (fun φ => (searchRTC φ).enc) :=
  ⟨ChildB.M, ChildB.ptc_of_poly ChildB.M_poly, ChildB.M_input⟩
