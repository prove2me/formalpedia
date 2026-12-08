-- Prove2me | solution 1 for PPSLattice.uniformNand_code_adapter
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:53:54.111663+00:00
-- url     : https://prove2.me/submissions/74628a5e-4e73-4fbf-bd9f-064bd12695ff

import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Definitions.hex_d1.hex_8a.Def_PPSLattice_FigCircuitOps
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

end BeyondDS

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary Turing
set_option autoImplicit false

namespace PPSLattice

private abbrev unaryTransducer : Transducer where
  Q := Fin 3
  initial := 0
  next q _ := if q = 0 then (1, [true]) else if q = 1 then (2, []) else (0, [])
  finish _ := [false]

private theorem run_unaryTransducer (w : Str) :
    unaryTransducer.run 0 (encodeList encodeBool w) = encNat w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: unaryTransducer.run 0 (encodeList encodeBool w) = encNat (w.length + 1)
    rw [ih]
    rfl

/-- Render the length of an input list as unary, using the standard Boolean list encoding. -/
noncomputable def unaryListLength : PolyProgram (encodeList encodeBool) id
    (fun w : Str => encNat w.length) :=
  unaryTransducer.program.of_word run_unaryTransducer

/-- Serialize a natural number in unary, capped by an explicit word-length budget. -/
noncomputable def boundedUnary : PolyProgram (encodePair id Nat.bits) id
    (fun x : Str × ℕ => encNat (min x.2 x.1.length)) := by
  let input := PolyProgram.wordAsList.product (PolyProgram.identity Nat.bits)
  let select := PolyProgram.listTake (ea := encodeBool) false
  exact ((input.comp select).comp unaryListLength).congr _ (fun x => by simp [List.length_take])


end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

abbrev CircData := List (ℕ × ℕ) × List ℕ

private noncomputable def twoRawFields : PolyProgram (encodePair id id) id
    (fun x : Str × Str => BeyondDS.tup [x.1, x.2]) := by
  let f := PolyProgram.fst (id : Str → Str) (id : Str → Str)
  let g := PolyProgram.snd (id : Str → Str) (id : Str → Str)
  let second := (g.fanout (PolyProgram.constant (encodePair id id) (encodeList id) [])).comp
    (PolyProgram.listCons id)
  exact ((f.fanout second).comp (PolyProgram.listCons id) |>.comp BeyondDS.tupPolyProgram).congr _
    (fun _ => rfl)

private noncomputable def serializeGate : PolyProgram (encodePair id (enc : ℕ × ℕ → Str)) id
    (fun x : Str × (ℕ × ℕ) =>
      BeyondDS.tup [encNat (min x.2.1 x.1.length), encNat (min x.2.2 x.1.length)]) := by
  let budget := PolyProgram.fst (id : Str → Str) (enc : ℕ × ℕ → Str)
  let gate := PolyProgram.snd (id : Str → Str) (enc : ℕ × ℕ → Str)
  let one := (budget.fanout (gate.comp (PolyProgram.fst Nat.bits Nat.bits))).comp boundedUnary
  let two := (budget.fanout (gate.comp (PolyProgram.snd Nat.bits Nat.bits))).comp boundedUnary
  exact ((one.fanout two).comp twoRawFields).congr _ (fun _ => rfl)

def serialize (fuel : Str) (C : CircData) : Str :=
  BeyondDS.tup [BeyondDS.tup (C.1.map fun g =>
    BeyondDS.tup [encNat (min g.1 fuel.length), encNat (min g.2 fuel.length)]),
    BeyondDS.tup (C.2.map fun o => encNat (min o fuel.length))]

noncomputable def serializeProgram : PolyProgram (encodePair id (enc : CircData → Str)) id
    (fun x : Str × CircData => serialize x.1 x.2) := by
  let fuel := PolyProgram.fst (id : Str → Str) (enc : CircData → Str)
  let data := PolyProgram.snd (id : Str → Str) (enc : CircData → Str)
  let gates := data.comp (PolyProgram.fst (enc : List (ℕ × ℕ) → Str) (enc : List ℕ → Str))
  let outs := data.comp (PolyProgram.snd (enc : List (ℕ × ℕ) → Str) (enc : List ℕ → Str))
  let gateStrings := (fuel.fanout gates).comp (serializeGate.listMapWith (0, 0) [])
  let outStrings := (fuel.fanout outs).comp (boundedUnary.listMapWith 0 [])
  let gCode := gateStrings.comp BeyondDS.tupPolyProgram
  let oCode := outStrings.comp BeyondDS.tupPolyProgram
  exact ((gCode.fanout oCode).comp twoRawFields).congr _ (fun _ => rfl)

theorem serialize_correct (fuel : Str) (C : RestrictedDec.Circuit)
    (hG : ∀ g ∈ C.gates, g.1 ≤ fuel.length ∧ g.2 ≤ fuel.length)
    (hO : ∀ o ∈ C.outs, o ≤ fuel.length) :
    serialize fuel (C.gates, C.outs) = C.code := by
  have hg : C.gates.map (fun g =>
      BeyondDS.tup [encNat (min g.1 fuel.length), encNat (min g.2 fuel.length)]) =
      C.gates.map (fun g => BeyondDS.tup [encNat g.1, encNat g.2]) := by
    apply List.map_congr_left
    intro g hg
    rw [Nat.min_eq_left (hG g hg).1, Nat.min_eq_left (hG g hg).2]
  have ho : C.outs.map (fun o => encNat (min o fuel.length)) = C.outs.map encNat := by
    apply List.map_congr_left
    intro o ho
    exact congrArg encNat (Nat.min_eq_left (hO o ho))
  simp only [serialize, RestrictedDec.Circuit.code, hg, ho]


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.UniformNand

private abbrev Gate := PPADSIS.SubexpSIS.Gate
private abbrev Circuit := PPADSIS.SubexpSIS.Circuit
abbrev NandGate := ℕ × ℕ

/-- Address source input wires using either the hardwired constant gates or the live variables.
Source gate wires occupy the third output of their fixed-size NAND blocks. -/
def address (h : Str) (ell wire : ℕ) : ℕ :=
  if wire < h.length then if h.getD wire false then ell else ell + 1
  else if wire < h.length + ell then wire - h.length
  else ell + 2 + 3 * (wire - (h.length + ell)) + 2

/-- Translate a source gate into three NAND gates, with the value on the third output. -/
def block (h : Str) (ell k : ℕ) : Gate → List NandGate
  | .const b =>
    let i := if b then ell + 1 else ell
    [(ell, ell), (ell, ell), (i, i)]
  | .not i => [(ell, ell), (ell, ell), (address h ell i, address h ell i)]
  | .and i j =>
    let start := ell + 2 + 3 * k
    [(address h ell i, address h ell j), (ell, ell), (start, start)]
  | .or i j =>
    let start := ell + 2 + 3 * k
    [(address h ell i, address h ell i), (address h ell j, address h ell j), (start, start + 1)]

/-- Translate a source gate list, beginning after `k` source gates. -/
def blocks (h : Str) (ell : ℕ) : ℕ → List Gate → List NandGate
  | _, [] => []
  | k, g :: gs => block h ell k g ++ blocks h ell (k + 1) gs

/-- Hardwire a prefix of the source inputs and convert the circuit to NAND. -/
def hardwire (h : Str) (ell : ℕ) (C : Circuit) : RestrictedDec.Circuit where
  gates := [(ell, ell), (ell, ell)] ++ blocks h ell 0 C.gates
  outs := C.outs.map (address h ell)

private abbrev nandStep (w : Str) (g : NandGate) : Str :=
  w ++ [!(w.getD g.1 false && w.getD g.2 false)]

private abbrev sourceStep (w : Str) (g : Gate) : Str := w ++ [g.value w]

private structure Invariant (h : Str) (ell k : ℕ) (W V : Str) : Prop where
  sourceLen : W.length = h.length + ell + k
  nandLen : V.length = ell + 2 + 3 * k
  agree : ∀ o, V.getD (address h ell o) false = W.getD o false

private theorem address_lt {h : Str} {ell k o : ℕ} (ho : o < h.length + ell + k) :
    address h ell o < ell + 2 + 3 * k := by
  unfold address
  split
  · split <;> omega
  · split <;> omega

private theorem address_at_least {h : Str} {ell k o : ℕ}
    (ho : h.length + ell + k ≤ o) : ell + 2 + 3 * k + 2 ≤ address h ell o := by
  unfold address
  split <;> rename_i h₁
  · omega
  · split <;> omega

private theorem address_boundary (h : Str) (ell k : ℕ) :
    address h ell (h.length + ell + k) = ell + 2 + 3 * k + 2 := by
  unfold address
  split <;> rename_i h₁
  · omega
  · split <;> omega

private theorem initial_agree (h b : Str) (ell : ℕ) (hb : b.length = ell) :
    Invariant h ell 0 (h ++ b) (b ++ [true, false]) where
  sourceLen := by simp [hb]
  nandLen := by simp [hb]
  agree o := by
    unfold address
    split
    · rename_i ho
      rw [List.getD_append _ _ _ _ ho]
      cases hh : h.getD o false
      · simp [hb]
      · simp [hb]
    · rename_i ho
      split
      · rename_i htotal
        rw [List.getD_append_right h b false o (by omega)]
        exact List.getD_append b [true, false] false _ (by omega)
      · rename_i htotal
        rw [List.getD_eq_default (b ++ [true, false]) false (by simp [hb]; omega),
          List.getD_eq_default (h ++ b) false (by simpa [hb] using Nat.le_of_not_gt htotal)]

private theorem getD_pad {h : Str} {ell k : ℕ} {W V pad : Str}
    (I : Invariant h ell k W V) (hpad : pad.length ≤ 2) (o : ℕ) :
    (V ++ pad).getD (address h ell o) false = W.getD o false := by
  by_cases ho : o < W.length
  · rw [List.getD_append _ _ _ _ (I.nandLen ▸ address_lt (I.sourceLen ▸ ho))]
    exact I.agree o
  · have haddr := address_at_least (h := h) (ell := ell) (k := k) (o := o)
      (I.sourceLen ▸ Nat.le_of_not_gt ho)
    rw [List.getD_eq_default _ _ (by simp only [List.length_append, I.nandLen]; omega),
      List.getD_eq_default _ _ (Nat.le_of_not_gt ho)]

private theorem getD_constants {h : Str} {ell k : ℕ} {W V pad b : Str}
    (I : Invariant h ell k W V) (hb : b.length = ell)
    (hprefix : (V.take (ell + 2)) = b ++ [true, false]) :
    (V ++ pad).getD ell false = true ∧ (V ++ pad).getD (ell + 1) false = false := by
  have hlen : ell + 2 ≤ V.length := by rw [I.nandLen]; omega
  have get_prefix (o : ℕ) (ho : o < ell + 2) :
      (V ++ pad).getD o false = (b ++ [true, false]).getD o false := by
    have hv : o < V.length := by omega
    have htake : o < (V.take (ell + 2)).length := by simp [List.length_take]; omega
    rw [List.getD_append V pad false o hv, ← hprefix, List.getD_eq_getElem V false hv,
      List.getD_eq_getElem _ false htake, List.getElem_take]
  constructor
  · rw [get_prefix ell (by omega)]
    simp [hb]
  · rw [get_prefix (ell + 1) (by omega)]
    simp [hb]

private theorem read_started (V : Str) (b : Bool) (pad : Str) :
    (V ++ [b] ++ pad).getD V.length false = b := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

private theorem read_second (V : Str) (a b : Bool) :
    (V ++ [a, b]).getD (V.length + 1) false = b := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem block_eval {h : Str} {ell k : ℕ} {W V b : Str}
    (I : Invariant h ell k W V) (hb : b.length = ell)
    (hprefix : (V.take (ell + 2)) = b ++ [true, false]) (g : Gate) :
    ∃ a c : Bool, (block h ell k g).foldl nandStep V = V ++ [a, c, g.value W] := by
  have ht := fun pad : Str => (getD_constants (pad := pad) I hb hprefix).1
  have hf := fun pad : Str => (getD_constants (pad := pad) I hb hprefix).2
  have ht0 : V.getD ell false = true := by simpa only [List.append_nil] using ht []
  cases g with
  | const value =>
    cases value <;> refine ⟨false, false, ?_⟩ <;>
      simp only [block, List.foldl_cons, List.foldl_nil, nandStep, PPADSIS.SubexpSIS.Gate.value,
        ht0, ht, hf, Bool.and_self, Bool.not_true, Bool.not_false, List.append_assoc,
        List.singleton_append, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  | not o =>
    refine ⟨false, false, ?_⟩
    simp only [block, List.foldl_cons, List.foldl_nil, nandStep, ht0, ht, Bool.and_self,
      Bool.not_true, List.append_assoc, List.singleton_append, PPADSIS.SubexpSIS.Gate.value]
    rw [getD_pad I (pad := [false, false]) (by decide) o]
    rfl
  | and i j =>
    let x := !(W.getD i false && W.getD j false)
    refine ⟨x, false, ?_⟩
    simp only [block, List.foldl_cons, List.foldl_nil, nandStep, I.agree, ← I.nandLen]
    change (V ++ [x] ++ [!((V ++ [x]).getD ell false && (V ++ [x]).getD ell false)]) ++ _ = _
    rw [ht [x], Bool.and_self, Bool.not_true, read_started V x [false]]
    simp [x, PPADSIS.SubexpSIS.Gate.value, List.append_assoc]
  | or i j =>
    let x := !(W.getD i false)
    let y := !(W.getD j false)
    refine ⟨x, y, ?_⟩
    simp only [block, List.foldl_cons, List.foldl_nil, nandStep, I.agree, ← I.nandLen, Bool.and_self]
    rw [getD_pad I (pad := [x]) (by simp) j]
    change ((V ++ [x] ++ [y]) ++ [!((V ++ [x] ++ [y]).getD V.length false &&
      (V ++ [x] ++ [y]).getD (V.length + 1) false)]) = _
    have hsecond : (V ++ [x] ++ [y]).getD (V.length + 1) false = y := by
      simpa only [List.append_assoc, List.singleton_append] using read_second V x y
    rw [read_started V x [y], hsecond]
    simp [x, y, PPADSIS.SubexpSIS.Gate.value, List.append_assoc]

private theorem invariant_next {h : Str} {ell k : ℕ} {W V : Str}
    (I : Invariant h ell k W V) (g : Gate) (a c : Bool) :
    Invariant h ell (k + 1) (sourceStep W g) (V ++ [a, c, g.value W]) where
  sourceLen := by simp [I.sourceLen, Nat.add_assoc]
  nandLen := by simp only [List.length_append, I.nandLen]; simp; omega
  agree o := by
    rcases lt_trichotomy o W.length with ho | ho | ho
    · rw [List.getD_append _ _ _ _ (I.nandLen ▸ address_lt (I.sourceLen ▸ ho)),
        List.getD_append _ _ _ _ ho]
      exact I.agree o
    · subst o
      rw [I.sourceLen, address_boundary, ← I.nandLen]
      rw [List.getD_append_right V [a, c, g.value W] false _ (by omega)]
      rw [List.getD_append_right W [g.value W] false _ (by simp [I.sourceLen])]
      simp [I.sourceLen]
    · have hbound := address_at_least (h := h) (ell := ell) (k := k + 1) (o := o)
        (by rw [← Nat.add_assoc, ← I.sourceLen]; exact ho)
      rw [List.getD_eq_default _ _ (by simp only [List.length_append, I.nandLen]; simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]

private theorem invariant_fold (h b : Str) (ell : ℕ) (hb : b.length = ell)
    (gs : List Gate) (k : ℕ) (W V : Str) (I : Invariant h ell k W V)
    (hprefix : (V.take (ell + 2)) = b ++ [true, false]) :
    Invariant h ell (k + gs.length) (gs.foldl sourceStep W) ((blocks h ell k gs).foldl nandStep V) := by
  induction gs generalizing k W V with
  | nil => exact I
  | cons g gs ih =>
    obtain ⟨a, c, hv⟩ := block_eval I hb hprefix g
    simp only [blocks, List.foldl_append, hv, List.foldl_cons, List.length_cons]
    have hp : (V ++ [a, c, g.value W]).take (ell + 2) = b ++ [true, false] := by
      rw [List.take_append_of_le_length (by rw [I.nandLen]; omega), hprefix]
    have next := ih (k + 1) (sourceStep W g) (V ++ [a, c, g.value W]) (invariant_next I g a c) hp
    rwa [Nat.add_right_comm] at next

/-- Three NAND gates per source gate suffice, and a hardwired prefix contributes two constants. -/
theorem hardwire_gate_count (h : Str) (ell : ℕ) (C : Circuit) :
    (hardwire h ell C).gates.length = 2 + 3 * C.gates.length := by
  have hk (k : ℕ) (gs : List Gate) : (blocks h ell k gs).length = 3 * gs.length := by
    induction gs generalizing k with
    | nil => rfl
    | cons g gs ih => cases g <;> simp [blocks, block, ih, Nat.mul_succ]
  simp [hardwire, hk]
  omega

/-- Hardwiring the prefix and translating to NAND preserves the complete output list. -/
theorem hardwire_eval (h b : Str) (ell : ℕ) (hb : b.length = ell) (C : Circuit) :
    (hardwire h ell C).eval b = C.eval (h ++ b) := by
  have base : [(ell, ell), (ell, ell)].foldl nandStep b = b ++ [true, false] := by
    exact constCircuit_wires ell [] b hb
  have hp : (b ++ [true, false]).take (ell + 2) = b ++ [true, false] := by
    apply List.take_of_length_le
    simp [hb]
  have final := invariant_fold h b ell hb C.gates 0 _ _ (initial_agree h b ell hb) hp
  unfold hardwire RestrictedDec.Circuit.eval PPADSIS.SubexpSIS.Circuit.eval
  rw [List.foldl_append, base, List.map_map]
  apply List.map_congr_left
  intro o _
  exact final.agree o


end PPSLattice.UniformNand

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.UniformNand


abbrev GateData := Bool × Bool × ℕ × ℕ
abbrev SourceData := ℕ × List GateData × List ℕ

private def field (tail : Bool) (w : Str) : Str := (WordTransducer.projecting tail).run none w

private def readNat (w : Str) : ℕ × Str := (decBin (field false w), field true w)

private def readGate (w : Str) : GateData × Str :=
  let tag₁ := w.head?.getD false
  let tag₂ := w.tail.head?.getD false
  let payload := w.tail.tail
  let first := readNat payload
  let second := readNat first.2
  if tag₁ then ((tag₁, tag₂, first.1, second.1), second.2)
  else if tag₂ then ((tag₁, tag₂, first.1, 0), first.2)
  else ((tag₁, tag₂, if payload.head?.getD false then 1 else 0, 0), payload.tail)

/-- A typed representation of each source gate using the same two-bit tag as its wire code. -/
def gateData : Gate → GateData
  | .const b => (false, false, if b then 1 else 0, 0)
  | .not i => (false, true, i, 0)
  | .and i j => (true, false, i, j)
  | .or i j => (true, true, i, j)

/-- Source circuit data in the native list/pair encoding instead of the serialized circuit word. -/
def sourceData (C : Circuit) : SourceData := (C.nIn, C.gates.map gateData, C.outs)

private theorem quote_bits (n : ℕ) : quote n.bits = PPADSIS.SubexpSIS.encNat n := by
  unfold PPADSIS.SubexpSIS.encNat
  induction n.bits with
  | nil => rfl
  | cons b w ih => simp only [quote, List.flatMap_cons, List.cons_append, ih, List.nil_append]

private theorem decBin_bits (n : ℕ) : decBin n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit t n ht ih =>
    rw [Nat.bits_append_bit n t ht]
    exact congrArg (Nat.bit t) ih

private theorem readNat_append (n : ℕ) (rest : Str) :
    readNat (PPADSIS.SubexpSIS.encNat n ++ rest) = (n, rest) := by
  unfold readNat field
  rw [← quote_bits, WordTransducer.projecting_pair, WordTransducer.projecting_pair]
  simp [decBin_bits]

private theorem readGate_append (g : Gate) (rest : Str) :
    readGate (g.enc ++ rest) = (gateData g, rest) := by
  cases g with
  | const b => cases b <;> rfl
  | not i =>
    change ((false, true, (readNat (PPADSIS.SubexpSIS.encNat i ++ rest)).1, 0),
      (readNat (PPADSIS.SubexpSIS.encNat i ++ rest)).2) = _
    rw [readNat_append]
    rfl
  | and i j =>
    simp only [readGate, PPADSIS.SubexpSIS.Gate.enc, gateData, List.cons_append, List.nil_append,
      List.head?_cons, List.tail_cons, Option.getD_some, ite_true]
    rw [List.append_assoc, readNat_append, readNat_append]
  | or i j =>
    simp only [readGate, PPADSIS.SubexpSIS.Gate.enc, gateData, List.cons_append, List.nil_append,
      List.head?_cons, List.tail_cons, Option.getD_some, ite_true]
    rw [List.append_assoc, readNat_append, readNat_append]

private theorem project_length (tail : Bool) (state : Option Bool) (w : Str) :
    ((WordTransducer.projecting tail).run state w).length ≤ w.length := by
  induction w generalizing state with
  | nil => cases state <;> rfl
  | cons b w ih =>
    have h := fun s => ih s
    cases state with
    | none => exact (h (some (!b))).trans (by simp)
    | some s =>
      cases s <;> cases tail <;>
        simp [WordTransducer.projecting, Transducer.run, List.length_cons] at h ⊢ <;>
        first | omega | exact (h _).trans (by omega)

private theorem readNat_remainder (w : Str) : (readNat w).2.length ≤ w.length :=
  project_length true none w

private theorem readGate_remainder (w : Str) : (readGate w).2.length ≤ w.length := by
  unfold readGate
  dsimp only
  have h₁ := readNat_remainder w.tail.tail
  have h₂ := readNat_remainder (readNat w.tail.tail).2
  have ht₁ : w.tail.length ≤ w.length := by simp [List.length_tail]
  have ht₂ : w.tail.tail.length ≤ w.tail.length := by simp [List.length_tail]
  have ht₃ : w.tail.tail.tail.length ≤ w.tail.tail.length := by simp [List.length_tail]
  split
  · exact h₂.trans (h₁.trans (ht₂.trans ht₁))
  · split
    · exact h₁.trans (ht₂.trans ht₁)
    · exact ht₃.trans (ht₂.trans ht₁)

private noncomputable def rawField (tail : Bool) : PolyProgram id id (field tail) :=
  (WordTransducer.projecting tail).program.congr _ (fun _ => rfl)

@[fun_prop] private theorem poly_field (tail : Bool) : Poly (field tail) :=
  ⟨((BooleanLists.unpackProgram.comp (rawField tail)).comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩

@[fun_prop] private theorem poly_readNat : Poly readNat :=
  Poly.pair (Poly.comp poly_decBin (poly_field false)) (poly_field true)

private theorem poly_readGate : Poly readGate := by
  unfold readGate
  dsimp only
  fun_prop

private def readMany {α : Type} (f : Str → α × Str) : ℕ → Str → List α × Str
  | 0, w => ([], w)
  | n + 1, w =>
    let (a, rest) := f w
    let (as, tail) := readMany f n rest
    (a :: as, tail)

private theorem readMany_encoding {α β : Type} (read : Str → β × Str) (encode : α → Str)
    (data : α → β) (read_append : ∀ a w, read (encode a ++ w) = (data a, w))
    (as : List α) (w : Str) :
    readMany read as.length (as.flatMap encode ++ w) = (as.map data, w) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [readMany, List.length_cons, List.flatMap_cons, List.append_assoc, read_append,
      ih, List.map_cons]

private theorem enough_input {α : Type} (encode : α → Str) (h : ∀ a, 1 ≤ (encode a).length)
    (as : List α) (tail : Str) : as.length ≤ (as.flatMap encode ++ tail).length := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; have := h a; omega

/-- Parse a source circuit code, stepping at most once for each bit after either count. -/
def decodeSource (raw : Str) : SourceData :=
  let n := readNat raw
  let g := readNat n.2
  let gs := readMany readGate (min g.1 g.2.length) g.2
  let q := readNat gs.2
  let os := readMany readNat (min q.1 q.2.length) q.2
  (n.1, gs.1, os.1)

theorem decodeSource_enc (C : Circuit) : decodeSource C.enc = sourceData C := by
  unfold decodeSource PPADSIS.SubexpSIS.Circuit.enc sourceData
  simp only [List.append_assoc, readNat_append]
  have gh := enough_input PPADSIS.SubexpSIS.Gate.enc (by intro g; cases g <;> simp [PPADSIS.SubexpSIS.Gate.enc])
    C.gates (PPADSIS.SubexpSIS.encNat C.outs.length ++ C.outs.flatMap PPADSIS.SubexpSIS.encNat)
  rw [Nat.min_eq_left gh, readMany_encoding _ _ _ readGate_append]
  rw [readNat_append]
  have oh := enough_input PPADSIS.SubexpSIS.encNat (by intro n; simp [PPADSIS.SubexpSIS.encNat]) C.outs []
  have oh' : C.outs.length ≤ (C.outs.flatMap PPADSIS.SubexpSIS.encNat).length := by simpa using oh
  rw [Nat.min_eq_left oh']
  have hh := readMany_encoding _ _ id readNat_append C.outs []
  simp only [List.append_nil, List.map_id] at hh
  rw [hh]



private abbrev ReadState (α : Type) := Str × List α

private def consume {α : Type} (f : Str → α × Str) (input : ReadState α × Bool) : ReadState α :=
  let (a, rest) := f input.1.1
  (rest, a :: input.1.2)

private theorem readFold_correct {α : Type} (f : Str → α × Str) (clock : Str)
    (w : Str) (acc : List α) :
    clock.foldl (fun s b => consume f (s, b)) (w, acc) =
      ((readMany f clock.length w).2, (readMany f clock.length w).1.reverse ++ acc) := by
  induction clock generalizing w acc with
  | nil => rfl
  | cons b clock ih =>
    cases hf : f w with
    | mk a rest =>
      simp only [List.foldl_cons, List.length_cons, readMany, consume, hf]
      change clock.foldl (fun s b => consume f (s, b)) (rest, a :: acc) = _
      rw [ih]
      cases readMany f clock.length rest
      simp [List.reverse_cons, List.append_assoc]

private theorem readFold_bound {α : Type} [Coding α] {f : Str → α × Str}
    (P : PolyProgram enc enc f) (h : ∀ w, (f w).2.length ≤ w.length)
    (clock : Str) (s : ReadState α) (B : ℕ) (hB : (enc s.1).length ≤ B) :
    let out := clock.foldl (fun s b => consume f (s, b)) s
    (enc out.1).length ≤ B ∧
      (enc out.2).length ≤ (enc s.2).length + clock.length * (2 * P.sizeBound.eval B + 1) := by
  induction clock generalizing s with
  | nil => exact ⟨hB, by simp⟩
  | cons b clock ih =>
    have hm : (enc (f s.1).2).length ≤ (enc s.1).length := by
      change (encodeList encodeBool (f s.1).2).length ≤ (encodeList encodeBool s.1).length
      simpa only [BooleanLists.length] using Nat.mul_le_mul_left 3 (h s.1)
    have hx : (enc (f s.1).1).length ≤ P.sizeBound.eval B := by
      have hs := P.length_bound s.1
      change (encodePair enc enc (f s.1)).length ≤ _ at hs
      simp only [encodePair_length] at hs
      exact (by omega : (enc (f s.1).1).length ≤ P.sizeBound.eval (enc s.1).length).trans
        (polynomial_eval_mono P.sizeBound hB)
    let step := consume f (s, b)
    have hstep : (enc step.1).length ≤ B := hm.trans hB
    obtain ⟨hr, ha⟩ := ih step hstep
    refine ⟨hr, ha.trans ?_⟩
    change (encodeList enc ((f s.1).1 :: s.2)).length + _ ≤ (encodeList enc s.2).length + _
    simp only [EncodedList.cons_length, List.length_cons, Nat.add_mul, one_mul]
    omega

private noncomputable def foldReadProgram {α : Type} [Coding α] {f : Str → α × Str}
    (pf : Poly f) (h : ∀ w, (f w).2.length ≤ w.length) :
    PolyProgram (enc : Str × ReadState α → Str) (enc : ReadState α → Str)
      (fun x : Str × ReadState α => x.1.foldl (fun s b => consume f (s, b)) x.2) := by
  have Pstep : Poly (consume f) := by
    unfold consume
    dsimp only
    fun_prop
  let q := pf.program.sizeBound
  let Bound := 3 * Polynomial.X + 1 + Polynomial.X * (2 * q.comp Polynomial.X + 1)
  refine Pstep.program.listFold false Bound ?_
  intro clock s pre suf hpre
  let len := (encodePair (encodeList encodeBool) (enc : ReadState α → Str) (clock, s)).length
  have h₁ : (enc s.1).length ≤ len := by
    change (enc s.1).length ≤ (encodePair (encodeList encodeBool) (encodePair enc enc) (clock, s)).length
    simp only [encodePair_length]
    omega
  have h₂ : (enc s.2).length ≤ len := by
    change (enc s.2).length ≤ (encodePair (encodeList encodeBool) (encodePair enc enc) (clock, s)).length
    simp only [encodePair_length]
    omega
  have hg : pre.length ≤ len := by
    have hclock : pre.length ≤ clock.length := by rw [hpre, List.length_append]; omega
    have hlen : (encodeList encodeBool clock).length ≤ len := by
      dsimp [len]
      simp only [encodePair_length, Prod.fst, Prod.snd]
      omega
    exact hclock.trans ((EncodedList.length_le encodeBool clock).trans hlen)
  obtain ⟨hR, hA⟩ := readFold_bound pf.program h pre s len h₁
  let R := pre.foldl (fun s b => consume f (s, b)) s
  change (encodePair enc enc R).length ≤ Bound.eval len
  have hx := Nat.mul_le_mul_right (2 * q.eval len + 1) hg
  have hR' : (enc R.1).length ≤ len := hR
  have hA' : (enc R.2).length ≤ (enc s.2).length + pre.length * (2 * q.eval len + 1) := hA
  have hpart := Nat.add_le_add (Nat.mul_le_mul_left 2 hR') (le_refl (1 : ℕ))
  have hadd := hA'.trans (Nat.add_le_add h₂ hx)
  calc
    (encodePair enc enc R).length ≤ (2*len+1) + (len + len*(2*q.eval len+1)) := by
      rw [encodePair_length]
      exact Nat.add_le_add hpart hadd
    _ = Bound.eval len := by
      simp only [Bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
      ring

private def readBounded {α : Type} (f : Str → α × Str) (x : Str × ℕ) : List α × Str :=
  readMany f (min x.2 x.1.length) x.1

private theorem poly_readBounded {α : Type} [Coding α] [Inhabited α] {f : Str → α × Str}
    (pf : Poly f) (h : ∀ w, (f w).2.length ≤ w.length) : Poly (readBounded f) := by
  let start := (PolyProgram.listTake encodeBool false).fanout
    ((PolyProgram.fst (enc : Str → Str) Nat.bits).fanout
      (PolyProgram.constant (enc : Str × ℕ → Str) (enc : List α → Str) []))
  let fold := foldReadProgram pf h
  let finish := ((PolyProgram.snd (enc : Str → Str) (enc : List α → Str)).comp
    (PolyProgram.listReverse enc default)).fanout
    (PolyProgram.fst (enc : Str → Str) (enc : List α → Str))
  refine ⟨((start.comp fold).comp finish).congr _ ?_⟩
  intro x
  change (( _ : List α).reverse, _ ) = _
  dsimp [start, fold, finish, Function.comp_def]
  rw [readFold_correct, List.length_take]
  simp [readBounded]

private theorem poly_decodeSource : Poly decodeSource := by
  have hG := poly_readBounded poly_readGate readGate_remainder
  have hO := poly_readBounded poly_readNat readNat_remainder
  change Poly (fun raw : Str =>
    let n := readNat raw
    let g := readNat n.2
    let gs := readBounded readGate (g.2, g.1)
    let q := readNat gs.2
    let os := readBounded readNat (q.2, q.1)
    (n.1, gs.1, os.1))
  dsimp only
  fun_prop

/-- Native program for the exact bounded source circuit decoder. -/
noncomputable def decodeSourceProgram : PolyProgram (enc : Str → Str) (enc : SourceData → Str) decodeSource :=
  poly_decodeSource.program


end PPSLattice.UniformNand

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.UniformNand

private abbrev Nd := PackedCircuit.CircData

/-- The adapter takes the fixed prefix, an explicit tally clock for the live input length,
and the prefix-free description of a PPADSIS circuit. -/
abbrev AdapterInput := Str × Str × Str

private abbrev Context := Str × ℕ × SourceData

private def translateData (x : Context) (item : ℕ × GateData) : List NandGate :=
  let (h, ell, _) := x
  let (k, tag₁, tag₂, rawI, rawJ) := item
  let i := address h ell rawI
  let j := address h ell rawJ
  let start := ell + 2 + 3*k
  if tag₁ then
    if tag₂ then [(i,i),(j,j),(start,start+1)] else [(i,j),(ell,ell),(start,start)]
  else
    let last := if tag₂ then i else if rawI = 0 then ell else ell + 1
    [(ell,ell),(ell,ell),(last,last)]

private def translated (x : Context) : Nd :=
  let gs := x.2.2.2.1
  let os := x.2.2.2.2
  let start := [(x.2.1,x.2.1), (x.2.1,x.2.1)]
  (start ++ ((List.range gs.length).zip gs).flatMap (translateData x), os.map (address x.1 x.2.1))

@[fun_prop] private theorem poly_address : Poly (fun x : Str × ℕ × ℕ => address x.1 x.2.1 x.2.2) := by
  simp only [address, List.getD_eq_getElem?_getD]
  fun_prop

@[fun_prop] private theorem poly_addr_comp {α : Type} [Coding α] {h : α → Str} {n w : α → ℕ}
    (hh : Poly h) (hn : Poly n) (hw : Poly w) : Poly (fun i => address (h i) (n i) (w i)) :=
  Poly.comp poly_address (Poly.pair hh (Poly.pair hn hw))

@[fun_prop] private theorem poly_cons_apply {α β : Type} [Coding α] [Coding β]
    {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x :: g x) :=
  Poly.comp Poly.list_cons (Poly.pair hf hg)

@[fun_prop] private theorem poly_translate : Poly (fun x : Context × (ℕ × GateData) => translateData x.1 x.2) := by
  unfold translateData
  dsimp only
  fun_prop

private theorem poly_translated : Poly translated := by
  have hgs : Poly (fun x : Context => x.2.2.2.1) := by fun_prop
  have hz : Poly (fun x : Context => ((List.range x.2.2.2.1.length).zip x.2.2.2.1)) :=
    Poly.comp Poly.list_zip (Poly.pair (Poly.comp Poly.list_indices hgs) hgs)
  have hG := Poly.list_flatMap poly_translate hz
  have hPrefix : Poly (fun x : Context => [(x.2.1, x.2.1), (x.2.1, x.2.1)]) := by
    fun_prop
  have hWire : Poly (fun x : Context × ℕ => address x.1.1 x.1.2.1 x.2) := by
    fun_prop
  have hOuts : Poly (fun x : Context => x.2.2.2.2) := by fun_prop
  exact Poly.pair (Poly.comp Poly.list_append (Poly.pair hPrefix hG)) (Poly.list_map hWire hOuts)

private theorem translateData_gate (h : Str) (ell k : ℕ) (src : SourceData) (g : Gate) :
    translateData (h,ell,src) (k,gateData g) = block h ell k g := by
  cases g with
  | const b => cases b <;> rfl
  | not i => rfl
  | and i j => rfl
  | or i j => rfl

private theorem translateData_blocks (h : Str) (ell k : ℕ) (src : SourceData) (gs : List Gate) :
    ((List.range' k gs.length).zip (gs.map gateData)).flatMap (translateData (h,ell,src)) =
      blocks h ell k gs := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.flatMap_cons,
      blocks, translateData_gate, ih]

private theorem translated_correct (h : Str) (ell : ℕ) (C : Circuit) :
    translated (h, ell, sourceData C) = ((hardwire h ell C).gates, (hardwire h ell C).outs) := by
  have eq := translateData_blocks h ell 0 (sourceData C) C.gates
  simp [translated, sourceData, hardwire, List.range_eq_range']
  exact eq

private def fuel (x : AdapterInput) : Str := x.2.1 ++ x.2.2 ++ x.2.2 ++ x.2.2 ++
  [false, false, false, false, false, false]

private def binaryOutput (x : AdapterInput) : Nd :=
  translated (x.1, x.2.1.length, decodeSource x.2.2)

/-- Decode a PPADSIS circuit and emit the code of its NAND translation. In valid use the
live input length is the clock length, and the source circuit reads the prefix followed by
the live input. Malformed codes pass through the bounded total parser and serializer. -/
def adapter (x : AdapterInput) : Str := PackedCircuit.serialize (fuel x) (binaryOutput x)

private theorem poly_fuel : Poly fuel := by
  unfold fuel
  fun_prop

private theorem poly_binaryOutput : Poly binaryOutput := by
  unfold binaryOutput
  apply Poly.comp poly_translated
  exact Poly.pair Poly.fst (Poly.pair (Poly.comp Poly.list_length (Poly.comp Poly.fst Poly.snd))
    (Poly.comp ⟨decodeSourceProgram⟩ (Poly.comp Poly.snd Poly.snd)))

/-- Polynomial-time native program for the hardwired NAND code adapter. -/
noncomputable def adapterProgram : PolyProgram (enc : AdapterInput → Str) id adapter :=
  (((poly_fuel.program.comp BooleanLists.unpackProgram).fanout poly_binaryOutput.program).comp
    PackedCircuit.serializeProgram).congr _ (fun _ => rfl)



private theorem address_bound {h : Str} {ell o n : ℕ} (ho : o < h.length + ell + n) :
    address h ell o < ell + 2 + 3*n := by
  unfold address
  split
  · split <;> omega
  · split <;> omega

private theorem gateWF_mono (g : Gate) {a b : ℕ} (h : a ≤ b) (hg : g.WF a) : g.WF b := by
  cases g <;> simp only [PPADSIS.SubexpSIS.Gate.WF] at hg ⊢ <;> omega

private theorem block_bound {h : Str} {ell k n : ℕ} {g : Gate}
    (hk : k < n) (hg : g.WF (h.length + ell + n)) (j : NandGate) (hj : j ∈ block h ell k g) :
    j.1 < ell + 2 + 3*n ∧ j.2 < ell + 2 + 3*n := by
  cases g with
  | const b => cases b <;> simp [block] at hj <;> rcases hj with rfl | rfl <;> simp <;> omega
  | not i =>
    have hi := address_bound (h := h) (ell := ell) (n := n) hg
    simp [block] at hj
    rcases hj with rfl | rfl <;> simp <;> omega
  | and i m =>
    have hi := address_bound (h := h) (ell := ell) (n := n) hg.1
    have hm := address_bound (h := h) (ell := ell) (n := n) hg.2
    simp [block] at hj
    rcases hj with rfl | rfl | rfl <;> simp <;> omega
  | or i m =>
    have hi := address_bound (h := h) (ell := ell) (n := n) hg.1
    have hm := address_bound (h := h) (ell := ell) (n := n) hg.2
    simp [block] at hj
    rcases hj with rfl | rfl | rfl <;> simp <;> omega

private theorem blocks_bound (h : Str) (ell n k : ℕ) (gs : List Gate) (hk : k + gs.length ≤ n)
    (hG : ∀ g ∈ gs, g.WF (h.length + ell + n)) (j : NandGate) (hj : j ∈ blocks h ell k gs) :
    j.1 < ell + 2 + 3*n ∧ j.2 < ell + 2 + 3*n := by
  induction gs generalizing k with
  | nil => simp [blocks] at hj
  | cons g gs ih =>
    simp only [blocks, List.mem_append] at hj
    rcases hj with hj | hj
    · exact block_bound (by simp only [List.length_cons] at hk; omega) (hG g (by simp)) j hj
    · exact ih (k+1) (by simp only [List.length_cons] at hk; omega) (fun g hg => hG g (by simp [hg])) hj

private theorem hardwire_wires_bound (h : Str) (ell : ℕ) (C : Circuit)
    (hN : C.nIn = h.length + ell) (hWF : C.WF) :
    (∀ g ∈ (hardwire h ell C).gates, g.1 < ell + 2 + 3*C.gates.length ∧
      g.2 < ell + 2 + 3*C.gates.length) ∧
    (∀ o ∈ (hardwire h ell C).outs, o < ell + 2 + 3*C.gates.length) := by
  have Pall : ∀ g ∈ C.gates, g.WF (h.length + ell + C.gates.length) := by
    intro g hg
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hg
    rw [← he]
    exact gateWF_mono _ (by omega) (hWF.1 j hj)
  constructor
  · intro g hg
    simp only [hardwire, List.mem_append] at hg
    rcases hg with hg | hg
    · have hh : g = (ell, ell) := by simpa using hg
      subst g
      simp
      omega
    · exact blocks_bound h ell C.gates.length 0 C.gates (by simp) Pall g hg
  · intro o ho
    simp only [hardwire, List.mem_map] at ho
    obtain ⟨j, hj, rfl⟩ := ho
    exact address_bound (by simpa [← hN] using hWF.2.1 j hj)

private theorem source_gates_count_le (C : Circuit) : C.gates.length ≤ C.enc.length := by
  have h (gs : List Gate) : gs.length ≤ (gs.flatMap PPADSIS.SubexpSIS.Gate.enc).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih => cases g <;> simp [PPADSIS.SubexpSIS.Gate.enc] at * <;> omega
  have ht := h C.gates
  unfold PPADSIS.SubexpSIS.Circuit.enc
  simp only [List.length_append]
  omega

/-- On a well-formed source circuit with the requested input width, the polynomial machine
emits exactly the code of the circuit with the physical prefix hardwired. -/
theorem adapter_correct (h clock : Str) (C : Circuit) (hN : C.nIn = h.length + clock.length)
    (hWF : C.WF) : adapter (h,clock,C.enc) = (hardwire h clock.length C).code := by
  unfold adapter binaryOutput
  simp only [decodeSource_enc, translated_correct]
  have bound : clock.length + 2 + 3*C.gates.length ≤ (fuel (h,clock,C.enc)).length := by
    have hg := source_gates_count_le C
    simp [fuel]
    omega
  obtain ⟨hG,hO⟩ := hardwire_wires_bound h clock.length C hN hWF
  exact PackedCircuit.serialize_correct _ _
    (fun g hg => ⟨(hG g hg).1.le.trans bound, (hG g hg).2.le.trans bound⟩)
    (fun o ho => (hO o ho).le.trans bound)


end PPSLattice.UniformNand

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice

/-- The native circuit-code adapter fixes a physical input prefix, preserves all remaining
inputs, and translates every source gate to three NAND gates. The adapter's middle field
is an explicit tally clock, so its length supplies the circuit's live input width. -/
theorem _root_.solution :
    ∃ (adapt : Str × Str × Str → Str)
      (K : Str → ℕ → PPADSIS.SubexpSIS.Circuit → RestrictedDec.Circuit),
      Nonempty (PolyProgram (enc : Str × Str × Str → Str) id adapt) ∧
      ∀ (h clock : Str) (C : PPADSIS.SubexpSIS.Circuit), C.WF →
        C.nIn = h.length + clock.length →
        adapt (h, clock, C.enc) = (K h clock.length C).code ∧
        (K h clock.length C).gates.length = 2 + 3 * C.gates.length ∧
        ∀ b : Str, b.length = clock.length → (K h clock.length C).eval b = C.eval (h ++ b) := by
  refine ⟨UniformNand.adapter, UniformNand.hardwire, ⟨UniformNand.adapterProgram⟩, ?_⟩
  intro h clock C hWF hN
  exact ⟨UniformNand.adapter_correct h clock C hN hWF,
    UniformNand.hardwire_gate_count h clock.length C,
    fun b hb => UniformNand.hardwire_eval h b clock.length hb C⟩


end PPSLattice

#print axioms solution
