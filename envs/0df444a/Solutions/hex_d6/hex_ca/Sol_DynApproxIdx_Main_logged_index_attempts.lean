-- Prove2me | solution 1 for DynApproxIdx.Main.logged_index_attempts
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T23:30:24.03564+00:00
-- url     : https://prove2.me/submissions/b5c75801-370f-4215-a29e-f5dc22d05644
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_02.hex_c2.Thm_DynApproxIdx_Main_private_index_service
import Theorems.hex_01.hex_6e.Thm_DynApproxIdx_Main_native_fallback_fits_bounded
import Theorems.hex_78.hex_13.Thm_DynApproxIdx_Main_IndexGeometry_maxLen_le_three_scale
import Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

open DynApproxIdx.Main.FlatIndex (isQuery wrap nextPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory)
open DynApproxIdx.Main.NativeRestrictedTrace (OperationResult)
open DynApproxIdx.Main.ReplayArray

theorem highInit {w k s : ℕ} (z : Config w)
    (hi : FixedScaleController.Initialized 0 0 k s
      (FixedScaleController.observe (initConfig w [k,s])) (FixedScaleController.observe z)) :
    (z.mem 129).toNat = s ∧ (z.mem 140).toNat = 0 ∧
    Log s [] (FixedScaleController.observe z).mem ∧
    (fun j => z.mem (high s j)) = fun _ => 0 := by
  obtain ⟨_,_,hh,_,hframe⟩ := hi
  have hs : (z.mem 129).toNat = s := hh ⟨1,by decide⟩
  have hf : (z.mem 140).toNat = 0 := hh ⟨12,by decide⟩
  have hm : (z.mem 141).toNat = 0 :=
    hframe 141 (Or.inr (by decide)) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  refine ⟨hs,hf,⟨hs,hm,?_⟩,?_⟩
  · intro i o h
    simp at h
  · funext j
    have hl : Nat.clog 2 s ≤ s := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    apply BitVec.eq_of_toNat_eq
    apply hframe (high s j)
    · exact Or.inr (by unfold high; omega)
    · unfold high; omega
    · right
      unfold FixedScaleController.header high
      omega
    · right
      unfold FixedScaleController.directory FixedScaleController.levels FixedScaleController.rounds high
      omega

theorem liveBelow {w s : ℕ} (v : Config w) :
    usedCells v ≤ {j | v.mem (high s j) ≠ 0}.encard + ((200+1024*s : ℕ) : ℕ∞) := by
  let C := 200 + 1024*s
  let H := {j | v.mem (high s j) ≠ 0}
  have hsub : {i | v.mem i ≠ 0} ⊆ high s '' H ∪ (↑(Finset.range C) : Set ℕ) := by
    intro i hi
    by_cases h : i < C
    · exact Or.inr (Finset.mem_range.mpr h)
    · have he : high s (i-C) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
      refine Or.inl ⟨i-C, ?_, he⟩
      change v.mem (high s (i-C)) ≠ 0
      rw [he]
      exact hi
  apply (Set.encard_mono hsub).trans
  apply (Set.encard_union_le _ _).trans
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact add_le_add (Set.encard_image_le (high s) H) le_rfl

theorem absorbEntry {s : ℕ} {A F H q : ℝ} (D : ℕ) (_hA : 0 < A)
    (hs : 2 ≤ s) (hF : 1 ≤ F) (hH : 1 ≤ H) (hq : 0 ≤ q) :
    let B := A + 4096 * (D+1 : ℝ)
    A*s*F*H + ((200+1024*s+128+D*(4*s+1) : ℕ) : ℝ) ≤ B*s*F*H ∧
    (D:ℝ)*(q+1) + A*(F+q)*H ≤ B*(F+q)*H := by
  intro B
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ 4096 * (D+1 : ℝ) := by positivity
  have hf0 : 0 ≤ F := zero_le_one.trans hF
  constructor
  · have hsFH : (s:ℝ) ≤ s * F * H :=
      (le_mul_of_one_le_right hs0 hF).trans
        (le_mul_of_one_le_right (mul_nonneg hs0 hf0) hH)
    have hbound := mul_le_mul_of_nonneg_left hsFH hd
    have hds := mul_le_mul_of_nonneg_left hs' hD
    unfold B
    push_cast
    linarith
  · have hqFH : q + 1 ≤ (F+q)*H :=
      (show q + 1 ≤ F + q by linarith).trans
        (le_mul_of_one_le_right (add_nonneg hf0 hq) hH)
    have hbound := mul_le_mul (show (D:ℝ) ≤ 4096*(D+1:ℝ) by linarith) hqFH
      (by linarith) hd
    unfold B
    linarith

theorem logFrame {s : ℕ} {es : List Op} {a b : ℕ → ℕ} (size : es.length ≤ 4*s)
    (lg : Log s es a) (keep : ∀ j, 128 ≤ j → j < 200+1024*s → j ≠ 130 →
      (j < 160 ∨ 200+8*s ≤ j) → b j = a j) : Log s es b := by
  refine ⟨(keep 129 (by decide) (by omega) (by decide) (.inl (by decide))).trans lg.1,
    (keep 141 (by decide) (by omega) (by decide) (.inl (by decide))).trans lg.2.1, ?_⟩
  intro i e he
  have old := lg.2.2 i e he
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
  have base : recordBase s = 200 + 8*s := rfl
  have h₀ := keep (recordBase s + 3*i) (by omega) (by omega) (by omega) (by omega)
  have h₁ := keep (recordBase s + 3*i + 1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := keep (recordBase s + 3*i + 2) (by omega) (by omega) (by omega) (by omega)
  cases e <;> simp only [Record, h₀, h₁, h₂] <;> exact old

/-- A prefix that emits no output can be charged before either outcome of
the fast handler. The combined time bound applies on successful tapes. -/
theorem prefixAttempt {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {img : NativeDirectFixedScaleInvariant.Image w}
    {σ : List Op} {s k entry fail i : ℕ} {o : Op} {bad : Prop}
    {A B S' B' : ℝ} {z y : Config w} {t : ℕ}
    (hrun : run R η z t = y)
    (early : ∀ j < t, ¬IsCompleted R (run R η z j))
    (space : ∀ j ≤ t, LeReal (usedCells (run R η z j)) S')
    (hout : y.output = z.output) (hA : A ≤ S') (hB : (t : ℝ) + B ≤ B')
    (attempt : Attempt R η img σ s k entry fail i o bad A B y) :
    Attempt R η img σ s k entry fail i o bad S' B' z := by
  obtain ⟨u, he, hs, result⟩ := attempt
  have shift (j : ℕ) : run R η z (t+j) = run R η y j := by
    rw [Nat.add_comm, run, Function.iterate_add_apply, ← hrun]
    rfl
  refine ⟨t+u, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjt : j < t
    · exact early j hjt
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hjt), shift]
      exact he _ (by omega)
  · intro j hj
    by_cases hjt : j ≤ t
    · exact space j hjt
    · rw [← Nat.add_sub_of_le (by omega : t ≤ j), shift]
      obtain ⟨m, hm, hle⟩ := hs (j-t) (by omega)
      exact ⟨m, hm, hle.trans hA⟩
  · rw [shift, ← hout]
    rcases result with ⟨out, hc, hi, ho, hr, hb⟩ | hfail
    · refine Or.inl ⟨out, hc, hi, ho, hr, ?_⟩
      intro good
      rw [Nat.cast_add]
      exact (add_le_add_right (hb good) _).trans hB
    · exact Or.inr hfail

section EntryLayout

open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (slotPc)

private theorem codeLength (x : Block) (pc : ℕ) : (x.code pc).length = x.size := by
  induction x generalizing pc <;>
    simp_all only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem splitCode {R a b : Program} {pc : ℕ} (h : At R pc (a ++ b)) :
    At R pc a ∧ At R (pc + a.length) b := by
  constructor
  · intro i hi
    exact (h i (by rw [List.length_append]; omega)).trans (List.getElem?_append_left hi)
  · intro i hi
    rw [Nat.add_assoc, h (a.length + i) (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem atHead {R : Program} {pc : ℕ} {op : Instr}
    (h : At R pc [op]) : R[pc]? = some op :=
  h 0 (Nat.zero_lt_succ 0)

open DynApproxIdx.Main.FixedScaleDispatch (commitPc frontPc machine routine decode increment)
open DynApproxIdx.Main.NativeInstallUpdateHandlers (updates goodEntry)
open DynApproxIdx.Main.NativeFallbackGate (accepted)

private theorem dispatchLayout (l p : ℕ) (u q : ℕ → Program) :
    let entry := startPc l p
    let edit := endPc entry
    let ask := edit + (u edit).length
    let R := machine l p u q
    R[entry]? = some (.read 0) ∧ At R edit (u edit) ∧ At R ask (q ask) := by
  let entry := startPc l p
  let edit := endPc entry
  let ask := edit + (u edit).length
  let init := (FixedScaleController.initProgram l p).emit
  let pre := init.code 0 ++ routine entry edit ask
  have hlen : pre.length = edit := by
    have front : (directQueryFront (frontPc entry) ask).length = 34 := rfl
    simp only [pre, routine, List.length_append, List.length_cons, List.length_nil,
      codeLength, front]
    change entry + _ = endPc entry
    simp only [endPc, commitPc, frontPc]
    omega
  have hall : At (machine l p u q) 0 (pre ++ u edit ++ q ask) := by
    intro i _
    rw [Nat.zero_add]
    rfl
  obtain ⟨hl, hq⟩ := splitCode hall
  obtain ⟨hp, hu⟩ := splitCode hl
  rw [Nat.zero_add, hlen] at hu
  rw [Nat.zero_add, List.length_append, hlen] at hq
  refine ⟨?_, hu, hq⟩
  have hr := (splitCode hp).2
  rw [Nat.zero_add, codeLength] at hr
  have hd := (splitCode (splitCode (splitCode (splitCode hr).1).1).1).1
  simp only [decode, Cmd.emit, Block.code, Prim.instr] at hd
  exact atHead (splitCode hd).1

private theorem gateLayout {R good tail : Program} {pc reject : ℕ}
    (h : At R pc (NativeFallbackGate.code flagCell pc reject ++ good ++ tail)) :
    At R (accepted flagCell pc) good := by
  have ha := (splitCode (splitCode h).1).2
  rw [NativeFallbackGate.code, List.length_append, codeLength, ← Nat.add_assoc] at ha
  exact ha

private theorem slotLayout (l p : ℕ) (ed qu : ℕ → Program) :
    let entry := startPc l p
    let edit := goodEntry (endPc entry)
    let ask := accepted flagCell (hardPc l p ed)
    let R := machineOf l p ed qu
    R[entry]? = some (.read 0) ∧ At R edit (ed edit) ∧ At R ask (qu ask) := by
  obtain ⟨hr, hu, hq⟩ := dispatchLayout l p
    (updates (commitPc (startPc l p)) ed)
    (fun hard => NativeFixedScaleResidualHandler.handler NativeFallbackEditFrame.base hard
      (commitPc (startPc l p)) qu)
  exact ⟨hr, gateLayout hu, gateLayout (splitCode hq).1⟩

private theorem wrappedTail {b : Bool} {R : Program} {entry pc : ℕ} {small : ℕ → Program}
    (h : At R pc (wrap b entry small pc)) :
    At R (nextPc b entry pc) (small (nextPc b entry pc)) := by
  have ht := (splitCode h).2
  rw [List.length_append, ← Nat.add_assoc] at ht
  exact ht

private theorem injectParts {R : Program} {cmd : Cmd} {fast : ℕ → Program} {pc : ℕ}
    (h : At R pc (inject cmd fast pc)) :
    At R pc (cmd.emit.code pc) ∧ At R (pc+cmd.emit.size) (fast (pc+cmd.emit.size)) := by
  obtain ⟨hl, hr⟩ := splitCode h
  rw [codeLength] at hr
  exact ⟨hl, hr⟩

private theorem injectEnd (cmd : Cmd) (fast : ℕ → Program) (pc : ℕ) :
    pc + (inject cmd fast pc).length = pc + cmd.emit.size + (fast (pc + cmd.emit.size)).length := by
  rw [inject, List.length_append, codeLength, Nat.add_assoc]

/-- The selected preparation code precedes the fast handler. The full query
prefix, including preparation, determines the recovery address. -/
theorem entryLayout (prep : Bool → Cmd) (ed qu : ℕ → Program) (o : Op) :
    let entry := startPc 0 0
    let e := inject (prep false) ed
    let q := inject (prep true) qu
    let edit := wrap false entry e
    let query := wrap true entry (extend entry q)
    let R := machineOf 0 0 edit query
    let pc := nextPc (isQuery o) entry (slotPc 0 0 edit o)
    let cmd := prep (isQuery o)
    let mid := pc + cmd.emit.size
    R[entry]? = some (.read 0) ∧ At R pc (cmd.emit.code pc) ∧
    At R mid ((if isQuery o then qu else ed) mid) ∧
    pc + (q pc).length = pc + (prep true).emit.size + (qu (pc + (prep true).emit.size)).length := by
  obtain ⟨hr, he, hq⟩ := slotLayout 0 0
    (wrap false (startPc 0 0) (inject (prep false) ed))
    (wrap true (startPc 0 0) (extend (startPc 0 0) (inject (prep true) qu)))
  refine ⟨hr, ?_⟩
  have hedit := injectParts (wrappedTail he)
  have hquery := injectParts (splitCode (wrappedTail hq)).1
  cases o with
  | ins _ _ | del _ => exact ⟨hedit.1, hedit.2, injectEnd _ _ _⟩
  | qry _ _ => exact ⟨hquery.1, hquery.2, injectEnd _ _ _⟩

end EntryLayout

private theorem keepWord (u : NatState) (p x j : ℕ) (h : j ≠ p) :
    (u.put p x).mem j = u.mem j := Function.update_of_ne h _ _

private theorem putWord (u : NatState) (p x : ℕ) :
    (u.put p x).mem p = x := Function.update_self _ _ _

private theorem storeAt {R i v : ℕ} {u : NatState} {a e : Expr}
    (sa : a.small R u.mem) (ha : a.eval u.mem = i) (hi : 128 ≤ i)
    (se : e.small R u.mem) (he : e.eval u.mem = v) :
    BEval R (.store a e) u 1 (u.put i v) := by
  subst i v
  exact Executes.store sa (.inr hi) se

private theorem nextRecord_ok {R s l : ℕ} {u : NatState}
    (hr : 200 + 24*s < R) (hl : l < 4*s) (hs : u.mem 129 = s) (hc : u.mem 141 = l) :
    nextRecord.small R u.mem ∧ nextRecord.eval u.mem = recordBase s + 3*l := by
  constructor
  · simp [nextRecord, Expr.small, Expr.eval, Outside, hs, hc]; omega
  · change 200 + 8 * u.mem 129 + 3 * u.mem 141 = _
    rw [hs, hc, recordBase]

private theorem extendLog {s : ℕ} {es : List Op} {o : Op} {u v : ℕ → ℕ}
    (h : Log s es u) (hs : v 129 = s) (hc : v 141 = es.length + 1)
    (pre : ∀ j, recordBase s ≤ j → j < recordBase s + 3 * es.length → v j = u j)
    (last : Record s es.length v o) : Log s (es ++ [o]) v := by
  refine ⟨hs, by simpa using hc, ?_⟩
  intro i e he
  by_cases lt : i < es.length
  · rw [List.getElem?_append_left lt] at he
    have old := h.2.2 i e he
    have h₀ := pre (recordBase s + 3*i) (by omega) (by omega)
    have h₁ := pre (recordBase s + 3*i + 1) (by omega) (by omega)
    have h₂ := pre (recordBase s + 3*i + 2) (by omega) (by omega)
    cases e <;> simp only [Record, h₀, h₁, h₂] <;> exact old
  · obtain ⟨ilt, _⟩ := List.getElem?_eq_some_iff.mp he
    have ii : i = es.length := by simp only [List.length_append, List.length_singleton] at ilt; omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at he
    cases he
    exact last

theorem appendRun (R s i p : ℕ) (T : List ℕ) (es : List Op) (o : Op) (u : NatState)
    (hr : 200 + 24*s < R) (hi : i < 4*s) (hl : es.length < 4*s)
    (ht : T.length ≤ 4*s) (log : Log s es u.mem)
    (h130 : u.mem 130 = i) (h5 : u.mem 5 = T.length) (h45 : u.mem 45 = p)
    (hop : (∃ x, o = .ins p x ∧ u.mem 4 = 0 ∧ u.mem 46 = x ∧ x < R ∧ p ≤ T.length) ∨
      (o = .del p ∧ u.mem 4 = 1 ∧ p < T.length)) :
    ∃ v, BEval R appendEdit u 7 v ∧ v.input = u.input ∧ v.output = u.output ∧
      v.mem 130 = i+1 ∧ v.mem 131 = (o.apply T).length ∧ Log s (es ++ [o]) v.mem ∧
      ∀ j, j ≠ 130 → j ≠ 131 → j ≠ 141 →
        (j < recordBase s + 3*es.length ∨ recordBase s + 3*es.length + 2 < j) →
        v.mem j = u.mem j := by
  let b := recordBase s + 3*es.length
  have large : 200 ≤ b := by unfold b recordBase; omega
  have small : b+2 < R := by unfold b recordBase; omega
  have pos : p ≤ T.length := by rcases hop with ⟨x, _, _, _, _, hp⟩ | ⟨_, _, hp⟩ <;> omega
  have tag : u.mem 4 < R := by rcases hop with ⟨x, _, h, _⟩ | ⟨_, h, _⟩ <;> omega
  let a := u.put b (u.mem 4)
  let c := a.put (b+1) p
  let x := if u.mem 4 = 0 then u.mem 46 else 0
  let d := c.put (b+2) x
  let e := d.put 131 (o.apply T).length
  let f := e.put 141 (es.length + 1)
  let v := f.put 130 (i+1)
  have au (j : ℕ) (hj : j < b) : a.mem j = u.mem j := keepWord _ _ _ _ (by omega)
  have cu (j : ℕ) (hj : j < b) : c.mem j = u.mem j := by
    unfold c
    rw [keepWord _ _ _ _ (by omega), au _ hj]
  have du (j : ℕ) (hj : j < b) : d.mem j = u.mem j := by
    unfold d
    rw [keepWord _ _ _ _ (by omega), cu _ hj]
  have aok : BEval R (.store nextRecord (reg 4)) u 1 a := by
    obtain ⟨sa, ha⟩ := nextRecord_ok hr hl log.1 log.2.1
    exact storeAt sa ha (by omega) (by change Outside 64 4 ∧ u.mem 4 < R; unfold Outside; omega) rfl
  have cok : BEval R (.store (nextRecord+1) (reg 45)) a 1 c := by
    obtain ⟨sa, ha⟩ := nextRecord_ok (u := a) hr hl
      ((au 129 (by omega)).trans log.1) ((au 141 (by omega)).trans log.2.1)
    refine storeAt ?_ ?_ (by omega) ?_ ((au 45 (by omega)).trans h45)
    · change nextRecord.small R a.mem ∧ 1 < R
      exact ⟨sa, by omega⟩
    · change nextRecord.eval a.mem + 1 = b + 1
      rw [ha]
    · change Outside 64 45 ∧ a.mem 45 < R
      rw [au _ (by omega)]
      unfold Outside; omega
  have branch : BEval R (.ifLt (reg 4) 1
      (.seq (.store (nextRecord+2) (reg 46)) (.store 131 (reg 5 + 1)))
      (.seq (.store (nextRecord+2) 0) (.store 131 (reg 5 - 1)))) c (1+(1+1)) e := by
    obtain ⟨sa, ha⟩ := nextRecord_ok (u := c) hr hl
      ((cu 129 (by omega)).trans log.1) ((cu 141 (by omega)).trans log.2.1)
    have ad : (nextRecord+2 : Expr).small R c.mem := ⟨sa, by change 2 < R; omega⟩
    have av : (nextRecord+2 : Expr).eval c.mem = b+2 := congrArg (· + 2) ha
    have test : (reg 4).small R c.mem ∧ (1 : Expr).small R c.mem := by
      change (Outside 64 4 ∧ c.mem 4 < R) ∧ 1 < R
      rw [cu _ (by omega)]; unfold Outside; omega
    have d5 := (du 5 (by omega)).trans h5
    rcases hop with ⟨y, eq, h4, h46, hy, hp⟩ | ⟨eq, h4, hp⟩
    · refine Executes.yes test ?_ (Executes.seq (u := d) ?_ ?_)
      · change c.mem 4 < 1
        rw [cu _ (by omega), h4]; decide
      · refine storeAt ad av (by omega) ?_ ?_
        · change Outside 64 46 ∧ c.mem 46 < R
          rw [cu _ (by omega)]; unfold Outside; omega
        · change c.mem 46 = x
          simp [cu 46 (by omega), x, h4]
      · refine storeAt (by change 131 < R; omega) rfl (by decide) ?_ ?_
        · change (Outside 64 5 ∧ d.mem 5 < R) ∧ 1 < R
          unfold Outside; omega
        · change d.mem 5 + 1 = (o.apply T).length
          simp [eq, Op.apply, min_eq_left hp]; omega
    · refine Executes.no test ?_ (Executes.seq (u := d) ?_ ?_)
      · change 1 ≤ c.mem 4
        rw [cu _ (by omega), h4]
      · refine storeAt ad av (by omega) (by change 0 < R; omega) ?_
        change 0 = x
        simp [x, h4]
      · refine storeAt (by change 131 < R; omega) rfl (by decide) ?_ ?_
        · change (Outside 64 5 ∧ d.mem 5 < R) ∧ 1 < R
          unfold Outside; omega
        · change d.mem 5 - 1 = (o.apply T).length
          rw [eq, Op.apply, List.length_eraseIdx_of_lt hp, d5]
  have fok : BEval R (.store 141 (.load 141 + 1)) e 1 f := by
    have ct : e.mem 141 = es.length := by
      unfold e
      rw [keepWord _ _ _ _ (by decide), du _ (by omega), log.2.1]
    refine storeAt (by change 141 < R; omega) rfl (by decide) ?_ ?_
    · change (141 < R ∧ Outside 64 141 ∧ e.mem 141 < R) ∧ 1 < R
      unfold Outside; omega
    · exact congrArg (· + 1) ct
  have vok : BEval R (.store 130 (.load 130 + 1)) f 1 v := by
    have ct : f.mem 130 = i := by
      unfold f e
      rw [keepWord _ _ _ _ (by decide), keepWord _ _ _ _ (by decide), du _ (by omega), h130]
    refine storeAt (by change 130 < R; omega) rfl (by decide) ?_ ?_
    · change (130 < R ∧ Outside 64 130 ∧ f.mem 130 < R) ∧ 1 < R
      unfold Outside; omega
    · exact congrArg (· + 1) ct
  have frame (j : ℕ) (h₁ : j ≠ 130) (h₂ : j ≠ 131) (h₃ : j ≠ 141)
      (hj : j < b ∨ b+2 < j) : v.mem j = u.mem j := by
    unfold v f e d c a
    rw [keepWord _ _ _ _ h₁, keepWord _ _ _ _ h₃, keepWord _ _ _ _ h₂,
        keepWord _ _ _ _ (by omega), keepWord _ _ _ _ (by omega), keepWord _ _ _ _ (by omega)]
  refine ⟨v, .seq aok (.seq cok (.seq branch (.seq fok vok))), rfl, rfl, putWord _ _ _, ?_, ?_, frame⟩
  · unfold v f e
    rw [keepWord _ _ _ _ (by decide), keepWord _ _ _ _ (by decide), putWord]
  · refine extendLog log ((frame 129 (by decide) (by decide) (by decide) (by omega)).trans log.1) ?_ ?_ ?_
    · unfold v f
      rw [keepWord _ _ _ _ (by decide), putWord]
    · intro j lj hj
      unfold recordBase at lj
      exact frame j (by omega) (by omega) (by omega) (.inl hj)
    · have vd (j : ℕ) (hj : b ≤ j) : v.mem j = d.mem j := by
        unfold v f e
        rw [keepWord _ _ _ _ (by omega), keepWord _ _ _ _ (by omega), keepWord _ _ _ _ (by omega)]
      have v0 : v.mem b = u.mem 4 := by
        rw [vd _ le_rfl]
        unfold d c a
        rw [keepWord _ _ _ _ (by omega), keepWord _ _ _ _ (by omega), putWord]
      have v1 : v.mem (b+1) = p := by
        rw [vd _ (by omega)]
        unfold d c
        rw [keepWord _ _ _ _ (by omega), putWord]
      have v2 : v.mem (b+2) = x := (vd _ (by omega)).trans (putWord _ _ _)
      rcases hop with ⟨y, eq, h4, h46, _, _⟩ | ⟨eq, h4, _⟩
      · rw [eq]
        exact ⟨v0.trans h4, v1, v2.trans (by simp [x, h4, h46])⟩
      · rw [eq]
        exact ⟨v0.trans h4, v1, v2.trans (by simp [x, h4])⟩

theorem appendRoom : appendEdit.room := by
  simp [Cmd.room, Expr.need, appendEdit, nextRecord]
  decide

structure Buffered (s k i n : ℕ) (P : List ℕ) (κ : QKind) (v : NatState) : Prop where
  input : v.input = []
  scale : v.mem 129 = s
  counter : v.mem 130 = i+1
  length : v.mem 131 = n
  pattern : wordsAt v.mem (161+4*s) P
  r0 : v.mem 0 = k
  r1 : v.mem 1 = P.length
  r2 : v.mem 2 = n
  r4 : v.mem 4 = 2+κ.code
  r5 : v.mem 5 = n
  r6 : v.mem 6 = k
  r16 : v.mem 16 = 161+4*s
  r17 : v.mem 17 = 160
  r31 : v.mem 31 = (if ShortWindow.canEdit κ then 1 else 0)
  r37 : v.mem 37 = 161+4*s+P.length
  r51 : v.mem 51 = (if reportingKind κ then 1 else 0)

def BufferSpec : Prop :=
  bufferQuery.room ∧ ∀ (R s k i n : ℕ) (P : List ℕ) (κ : QKind) (u : NatState),
    200+24*s < R → n ≤ 4*s → P.length ≤ 4*s → k < s → i < 4*s →
    (∀ x ∈ P, x < R) → u.mem 129 = s → u.mem 130 = i → u.mem 131 = n →
    u.mem 0 = P.length → u.mem 4 = 2+κ.code → u.mem 5 = n → u.mem 6 = k →
    u.input = P →
    ∃ v, BEval R bufferQuery u (4*P.length+11) v ∧ Buffered s k i n P κ v ∧
      v.output = u.output ∧
      ∀ j, 128 ≤ j → j ≠ 130 → (j < 161+4*s ∨ 161+4*s+P.length ≤ j) → v.mem j = u.mem j

private theorem assignReg {R j x : ℕ} {u : NatState} {e : Expr}
    (val : e.eval u.mem = x) (ok : e.small R u.mem) :
    BEval R (.set j e) u 1 (u.put j x) := by
  subst x
  exact Executes.set ok

theorem bufferCorrect : BufferSpec := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, native_read_raw_query_pattern.2, ?_⟩
    all_goals simp [Cmd.room, Expr.need] <;> decide
  intro R s k i n P κ u hR hn hm hk hi hP hs hidx hlen h0 h4 h5 h6 hin
  let a := u.put 16 (161+4*s)
  have st : BEval R (.set 16 (161 + 4 * .load 129)) u 1 a := by
    refine assignReg ?_ ?_
    · change 161+4*u.mem 129 = _
      rw [hs]
    · change 161 < R ∧ 4 < R ∧ 129 < R ∧ Outside 64 129 ∧ u.mem 129 < R
      unfold Outside
      omega
  obtain ⟨b, hb, pat, _, bi, bo, bf⟩ :=
    native_read_raw_query_pattern.1 R (161+4*s) P [] a (by omega) (by omega)
      (by simp [a, NatState.put]) (by simp [a, NatState.put, h0]) (by simpa [a, NatState.put]) hP
  have bu (j : ℕ) (hj : j < 161+4*s ∨ 161+4*s+P.length ≤ j)
      (hx : j ≠ 16 ∧ j ≠ 61 ∧ j ≠ 62) : b.mem j = u.mem j := by
    rw [bf j ⟨hx.2.1, hx.2.2, hj⟩]
    exact Function.update_of_ne hx.1 _ _
  have b0 := (bu 0 (by omega) (by decide)).trans h0
  have b4 := (bu 4 (by omega) (by decide)).trans h4
  have b5 := (bu 5 (by omega) (by decide)).trans h5
  have b6 := (bu 6 (by omega) (by decide)).trans h6
  have b16 : b.mem 16 = 161+4*s := by
    rw [bf _ (by unfold NativeRawPatternInput.preserves; omega)]
    simp [a, NatState.put]
  have b130 := (bu 130 (by omega) (by decide)).trans hidx
  have hcode : κ.code ≤ 3 := by cases κ <;> decide
  let c := b.put 17 160
  let e := c.put 31 ((2+κ.code)/4)
  let f := e.put 37 (161+4*s+P.length)
  let g := f.put 51 ((2+κ.code)%2)
  let h := g.put 1 P.length
  let l := h.put 2 n
  let q := l.put 0 k
  let v := q.put 130 (i+1)
  have c4 : c.mem 4 = 2+κ.code := by simp [c, NatState.put, b4]
  have e16 : e.mem 16 = 161+4*s := by simp [e, c, NatState.put, b16]
  have e0 : e.mem 0 = P.length := by simp [e, c, NatState.put, b0]
  have f4 : f.mem 4 = 2+κ.code := by simp [f, e, NatState.put, c4]
  have g0 : g.mem 0 = P.length := by simp [g, f, NatState.put, e0]
  have h5' : h.mem 5 = n := by simp [h, g, f, e, c, NatState.put, b5]
  have l6 : l.mem 6 = k := by simp [l, h, g, f, e, c, NatState.put, b6]
  have q130 : q.mem 130 = i := by simp [q, l, h, g, f, e, c, NatState.put, b130]
  have frame (j : ℕ) (hj : 128 ≤ j) (hneq : j ≠ 130) : v.mem j = b.mem j := by
    simp only [v, q, l, h, g, f, e, c, NatState.put]
    repeat rw [Function.update_of_ne (by omega)]
  have unchanged (j : ℕ) (hj : 128 ≤ j) (hneq : j ≠ 130)
      (hout : j < 161+4*s ∨ 161+4*s+P.length ≤ j) : v.mem j = u.mem j :=
    (frame j hj hneq).trans (bu j hout (by omega))
  refine ⟨v, ?_, ?_, bo, unchanged⟩
  · rw [show 4*P.length+11 = 1+((4*P.length+2)+8) by omega]
    refine Executes.seq st (.seq hb ?_)
    refine Executes.seq (u:=c) (m:=1) (n:=7) (assignReg rfl ?_) ?_
    · change 160 < R
      omega
    refine Executes.seq (u:=e) (m:=1) (n:=6) (assignReg ?_ ?_) ?_
    · change c.mem 4 / 4 = _
      rw [c4]
    · change (Outside 64 4 ∧ c.mem 4 < R) ∧ 4 < R
      unfold Outside
      omega
    refine Executes.seq (u:=f) (m:=1) (n:=5) (assignReg ?_ ?_) ?_
    · change e.mem 16 + e.mem 0 = _
      rw [e16,e0]
    · change (Outside 64 16 ∧ e.mem 16 < R) ∧ Outside 64 0 ∧ e.mem 0 < R
      unfold Outside
      omega
    refine Executes.seq (u:=g) (m:=1) (n:=4) (assignReg ?_ ?_) ?_
    · change f.mem 4 % 2 = _
      rw [f4]
    · change (Outside 64 4 ∧ f.mem 4 < R) ∧ 2 < R
      unfold Outside
      omega
    refine Executes.seq (u:=h) (m:=1) (n:=3) (assignReg g0 ?_) ?_
    · change Outside 64 0 ∧ g.mem 0 < R
      unfold Outside
      omega
    refine Executes.seq (u:=l) (m:=1) (n:=2) (assignReg h5' ?_) ?_
    · change Outside 64 5 ∧ h.mem 5 < R
      unfold Outside
      omega
    refine Executes.seq (u:=q) (m:=1) (n:=1) (assignReg l6 ?_) ?_
    · change Outside 64 6 ∧ l.mem 6 < R
      unfold Outside
      omega
    have counter : (Expr.load 130 + 1).eval q.mem = i+1 := by
      change q.mem 130 + 1 = _
      rw [q130]
    unfold v
    rw [← counter]
    apply Executes.store
    · change 130 < R
      omega
    · exact Or.inr (show 128 ≤ 130 by decide)
    · change (130 < R ∧ Outside 64 130 ∧ q.mem 130 < R) ∧ 1 < R
      unfold Outside
      omega
  · refine ⟨bi, (unchanged 129 (by decide) (by decide) (by omega)).trans hs, ?_,
      (unchanged 131 (by decide) (by decide) (by omega)).trans hlen, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, NatState.put]
    · intro j hj
      rw [frame _ (by omega) (by omega), pat _ hj]
    all_goals simp [v, q, l, h, g, f, e, c, NatState.put, b4, b5, b6, b16]
    all_goals cases κ <;> rfl

private theorem scale {c : ℝ} {k s : ℕ} (hc : 1 < c) (hk : 1 ≤ k) (hks : 2^k ≤ s) :
    1 ≤ Real.logb 2 s ∧ 1 ≤ c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ) := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^k) hks)
  have hL : (k : ℝ) ≤ Real.logb 2 s := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) sp).2
    rw [Real.rpow_natCast]
    exact_mod_cast hks
  have h1 : (1 : ℝ) ≤ Real.logb 2 s := le_trans (by exact_mod_cast hk) hL
  refine ⟨h1, (one_le_div (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).2 ?_⟩
  calc
    (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s)^k := pow_le_pow_left₀ (by positivity) hL k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem addCells {x y : ℕ∞} {a b : ℝ} {n : ℕ}
    (hx : LeReal x a) (hy : y ≤ x + (n : ℕ∞)) (hb : a + n ≤ b) :
    LeReal y b := by
  obtain ⟨m, hm, ha⟩ := hx
  rw [hm, ← Nat.cast_add] at hy
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
  refine ⟨y, rfl, le_trans ?_ hb⟩
  have hmn : y ≤ m + n := by exact_mod_cast hy
  exact le_trans (by exact_mod_cast hmn : (y : ℝ) ≤ ↑m + ↑n) (add_le_add_left ha _)

private theorem active {w k e upd hard i : ℕ} {o : Op} {T : List ℕ} {u v : Config w}
    (hd : Result e upd hard o k i T [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k T.length P.length κ = none) :
    ∀ j, 128 ≤ j → u.mem j = v.mem j := by
  have h := hd.2.2.2
  cases o with
  | ins p x => exact h.2.2.2.2.2
  | del p => exact h.2.2.2.2
  | qry κ P =>
    simp only [hn κ P rfl] at h
    exact h.2.2.2.2

private theorem chargePos (k : ℕ) (σ : List Op) (i : ℕ) : 0 ≤ queryCharge k σ i := by
  unfold queryCharge
  split
  · split <;> positivity
  · exact le_rfl

private theorem nextText {σ : List Op} {i : ℕ} {o : Op} (ho : σ[i]? = some o) :
    textAt σ (i+1) = o.apply (textAt σ i) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp ho
  unfold textAt
  rw [List.take_succ_eq_append_getElem h,List.foldl_append]; rfl

private theorem residual {k n : ℕ} {P : List ℕ} {κ : QKind}
    (h : directCount k n P.length κ = none) : P.length ≤ n+k := by
  cases κ <;> simp [directCount] at h <;> split_ifs at h <;> simp_all <;> omega
theorem capReplay {s sc : ℕ} (hs : 2 ≤ s) (hsc : s ≤ sc) :
    200+24*s < cap sc := by
  have hpow : 5^7 ≤ (sc+3)^7 := Nat.pow_le_pow_left (by omega) _
  calc
    200+24*s < 5^7 * (sc+3) := by omega
    _ ≤ (sc+3)^7 * (sc+3) := Nat.mul_le_mul_right _ hpow
    _ = cap sc := by unfold cap; rw [← pow_succ]

private def full {w : ℕ} (s : ℕ) (I : Image w) : Image w :=
  fun es T coins m =>
    es.length ≤ 4*s ∧ Log s es (fun j => (m j).toNat) ∧ (m 140).toNat = 0 ∧
    I es T coins (slice s m)

private theorem fullStable {w s : ℕ} (I : Image w) : Stable (full s I) := by
  intro es T coins m b h keep
  obtain ⟨hl,lg,hf,image⟩ := h
  have g : ∀ j, 128 ≤ j → j ≠ 130 → b j = m j := keep
  have eq : slice s b = slice s m := by
    funext j
    exact g (high s j) (by unfold high; omega) (by unfold high; omega)
  refine ⟨hl,logFrame hl lg (fun j hj _ ne _ => congrArg BitVec.toNat (g j hj ne)),?_,?_⟩
  · rw [g 140 (by decide) (by decide)]
    exact hf
  · rw [eq]; exact image

private theorem nextHistory {σ : List Op} {i : ℕ} {o : Op}
    (hi : σ[i]? = some o) :
    editHistory σ (i+1) = if isQuery o then editHistory σ i else editHistory σ i ++ [o] := by
  unfold editHistory
  rw [List.take_add_one, hi, List.filter_append]
  cases o <;> simp [isQuery, NativeDirectFixedScaleInvariant.isEdit]

private theorem room (q : Bool) : (prep q).room := by
  cases q
  · exact appendRoom
  · exact bufferCorrect.1

private def cold {w : ℕ} (s k i : ℕ) (σ : List Op) (m : ℕ → BitVec w) : Prop :=
  (m 128).toNat = k ∧ (m 130).toNat = i ∧ (m 131).toNat = (textAt σ i).length ∧
  (m 140).toNat = 0 ∧ Log s (editHistory σ i) (fun j => (m j).toNat)

private theorem recoverCold {w s k i : ℕ} {σ : List Op} {m b : ℕ → BitVec w}
    (h : cold s k i σ m) (len : (editHistory σ i).length ≤ 4*s)
    (keep : ∀ j, 128 ≤ j → j < high s 0 → b j = m j) : cold s k i σ b := by
  obtain ⟨h0,h1,h2,h3,log⟩ := h
  have g (j : ℕ) (lo : 128 ≤ j) (hi : j < 200+1024*s) : b j = m j :=
    keep j lo (by unfold high; omega)
  refine ⟨?_,?_,?_,?_,logFrame len log (fun j hj h' _ _ => congrArg BitVec.toNat (g j hj h'))⟩
  · rw [g 128 le_rfl (by omega)]; exact h0
  · rw [g 130 (by decide) (by omega)]; exact h1
  · rw [g 131 (by decide) (by omega)]; exact h2
  · rw [g 140 (by decide) (by omega)]; exact h3

private theorem logLength {σ : List Op} {i : ℕ} :
    (editHistory σ i).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le i σ)

set_option maxHeartbeats 2400000
private def spanOf : Op → ℕ
  | .qry _ P => P.length
  | _ => 0

private theorem spanCharge {σ : List Op} {i : ℕ} {o : Op} (k : ℕ) (hi : σ[i]? = some o) :
    (spanOf o : ℝ) ≤ queryCharge k σ i := by
  cases o with
  | ins p x => simp [spanOf,queryCharge,hi]
  | del p => simp [spanOf,queryCharge,hi]
  | qry κ P =>
    cases κ <;> simp [spanOf,queryCharge,hi]

private theorem prepare {w k s i e upd hard pc sc M : ℕ} {σ : List Op} {o : Op}
    {v u z : Config w} {I : Image w}
    (fit : NativeFallbackFitsBounded.Fits sc w M σ.length k σ i o)
    (len : M ≤ 4*s+1) (hi : i < 4*s) (hk : k < s) (hr : 200+24*s < cap sc)
    (hv : Invariant (full s I) σ k e i v)
    (hd : Result e upd hard o k i (textAt σ i) [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none)
    (gate : AfterGate u z pc) :
    ∃ t d, t ≤ 11 * (spanOf o + 1) ∧ spanOf o ≤ 4*s ∧
      BEval (cap sc) (prep (isQuery o)) (observe z) t d ∧ d.output = z.output ∧
      ∀ x : Config w, Matches d (view x) →
        Args s k (textAt σ i).length o x ∧ cold s k (i+1) σ x.mem ∧
        slice s x.mem = slice s v.mem := by
  have lg0 := hv.2.2.2.2.1
  have hx := hv.2.2.1
  have hf := hv.2.2.2.2.2.1
  have fr (j) (hj : 128 ≤ j) : (observe z).mem j = (v.mem j).toNat := by
    change (z.mem j).toNat = _
    rw [gate.mem _ (Or.inr hj) (by omega) (by omega),active hd hn j hj]
  have log := logFrame (show (editHistory σ i).length ≤ 4*s from logLength.trans hi.le)
    (b:=(observe z).mem) lg0 (fun j hj _ _ _ => fr j hj)
  have lo (j) (h : j < 64) (h7 : j ≠ 7) (h8 : j ≠ 8) :
      (observe z).mem j = (u.mem j).toNat :=
    congrArg BitVec.toNat (gate.mem _ (Or.inl h) h7 h8)
  have h4 := (lo 4 (by decide) (by decide) (by decide)).trans hd.1
  have h5 := (lo 5 (by decide) (by decide) (by decide)).trans hd.2.1
  have h6 := (lo 6 (by decide) (by decide) (by decide)).trans hd.2.2.1
  have h130 := (fr 130 (by decide)).trans hx.2.2
  have h131 := (fr 131 (by decide)).trans hx.2.1
  have nT := Nat.le_of_lt_succ (fit.lengths.1.trans_le len)
  have dispatch := hd.2.2.2
  have idx := fit.index.1
  have valid := fit.valid
  have hnext := nextText idx
  have history := nextHistory idx
  have hletter := fit.letters
  rw [hnext] at hletter
  have hi' : (editHistory σ (i+1)).length ≤ 4*s := logLength.trans hi
  by_cases q : ∃ κ P, o = .qry κ P
  · obtain ⟨κ,P,rfl⟩ := q
    have nd := hn κ P rfl
    simp only [nd] at dispatch
    obtain ⟨hp,_,limit⟩ := fit.query κ P rfl
    have hm := Nat.le_of_lt_succ ((limit (residual nd)).trans_le len)
    have h0 := (lo 0 (by decide) (by decide) (by decide)).trans dispatch.2.1
    have input : (observe z).input = P := gate.input.trans (dispatch.2.2.1.trans (List.append_nil P))
    obtain ⟨d,eval,fields,out,keep⟩ := bufferCorrect.2 _ _ _ _ _ P κ (observe z) hr nT hm hk hi
      hp log.1 h130 h131 h0 h4 h5 h6 input
    refine ⟨4*P.length+11,d,by change 4*P.length+11 ≤ 11 * (P.length+1); omega,hm,eval,out,?_⟩
    intro x h
    have get (j) (g : Outside 64 j) : (observe x).mem j = d.mem j := h.mem _ g
    have saved (j) (hj : 128 ≤ j) (ne : j ≠ 130) (g : j < 160 ∨ 200+8*s ≤ j) :
        (x.mem j).toNat = (v.mem j).toNat :=
      (get j (Or.inr hj)).trans ((keep j hj ne (by omega)).trans (fr j hj))
    refine ⟨⟨h.input.trans fields.input,(get 129 (Or.inr (by decide))).trans fields.scale,
      (get 4 (Or.inl (by decide))).trans fields.r4,(get 5 (Or.inl (by decide))).trans fields.r5,
      (get 6 (Or.inl (by decide))).trans fields.r6,?_⟩,?_,?_⟩
    · exact ⟨fun j hj => (get (161+4*s+j) (Or.inr (by omega))).trans (fields.pattern j hj),
        (get 0 (Or.inl (by decide))).trans fields.r0,
        (get 1 (Or.inl (by decide))).trans fields.r1,
        (get 2 (Or.inl (by decide))).trans fields.r2,
        (get 16 (Or.inl (by decide))).trans fields.r16,
        (get 17 (Or.inl (by decide))).trans fields.r17,
        (get 31 (Or.inl (by decide))).trans fields.r31,
        (get 37 (Or.inl (by decide))).trans fields.r37,
        (get 51 (Or.inl (by decide))).trans fields.r51⟩
    · unfold cold
      rw [hnext,history,if_pos (show isQuery (.qry κ P) = true from rfl)]
      exact ⟨(saved 128 le_rfl (by decide) (by omega)).trans hx.1,
        (get 130 (Or.inr (by decide))).trans fields.counter,
        (get 131 (Or.inr (by decide))).trans fields.length,
        (saved 140 (by decide) (by decide) (by omega)).trans hf,
        logFrame (logLength.trans hi.le) lg0 (fun j hj _ ne h => saved j hj ne h)⟩
    · funext j
      exact BitVec.eq_of_toNat_eq (saved (high s j) (by unfold high; omega)
        (by unfold high; omega) (by unfold high; omega))
  · obtain ⟨pos,h45,hop,empty,tag⟩ : ∃ p, (observe z).mem 45 = p ∧
        ((∃ x, o = .ins p x ∧ (observe z).mem 4 = 0 ∧ (observe z).mem 46 = x ∧
          x < cap sc ∧ p ≤ (textAt σ i).length) ∨
          (o = .del p ∧ (observe z).mem 4 = 1 ∧ p < (textAt σ i).length)) ∧
        (observe z).input = [] ∧ isQuery o = false := by
      have g := lo 45 (by decide) (by decide) (by decide)
      cases o with
      | ins p x =>
        have hx := hletter x (by simp [Op.apply])
        have hsc : sc < cap sc := lt_of_lt_of_le (by omega : sc < sc+3)
          (Nat.le_self_pow (by decide : 8 ≠ 0) _)
        exact ⟨p,g.trans dispatch.2.1,Or.inl ⟨x,rfl,h4,
          (lo 46 (by decide) (by decide) (by decide)).trans dispatch.2.2.1,
          hx.trans_lt hsc,valid⟩,gate.input.trans dispatch.2.2.2.1,rfl⟩
      | del p =>
        exact ⟨p,g.trans dispatch.2.1,Or.inr ⟨rfl,h4,valid⟩,gate.input.trans dispatch.2.2.1,rfl⟩
      | qry κ P => exact (q ⟨κ,P,rfl⟩).elim
    have length' : (editHistory σ i).length < 4*s := lt_of_le_of_lt logLength hi
    obtain ⟨d,eval,inp,out,cnt,len',log',keep⟩ := appendRun _ _ _ _ _ _ _ (observe z)
      hr hi length' nT log h130 h5 h45 hop
    have sp : spanOf o = 0 := by rcases hop with ⟨_,rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
    rw [tag,sp]
    refine ⟨7,d,by omega,by omega,eval,out,?_⟩
    intro x h
    have get (j) (g : Outside 64 j) : (observe x).mem j = d.mem j := h.mem _ g
    have regEq (j : ℕ) (g : j < 64) : (observe x).mem j = (observe z).mem j :=
      (get j (Or.inl g)).trans (keep j (by omega) (by omega) (by omega)
        (by unfold recordBase; omega))
    have low (j : ℕ) (g : 128 ≤ j) (b : j < 130 ∨ j = 140 ∨ high s 0 ≤ j) :
        (x.mem j).toNat = (v.mem j).toNat := by
      unfold high at b
      exact (get j (Or.inr g)).trans ((keep j (by omega) (by omega) (by omega)
        (by unfold recordBase; omega)).trans (fr j g))
    refine ⟨⟨h.input.trans (inp.trans empty),(low 129 (by decide) (by omega)).trans lg0.1,
      (regEq 4 (by decide)).trans h4,(regEq 5 (by decide)).trans h5,
      (regEq 6 (by decide)).trans h6,?_⟩,?_,?_⟩
    · rcases hop with ⟨x',rfl,_,a,_⟩ | ⟨rfl,_⟩
      · exact ⟨(regEq 45 (by decide)).trans h45,(regEq 46 (by decide)).trans a⟩
      · exact (regEq 45 (by decide)).trans h45
    · unfold cold
      have hist : editHistory σ (i+1) = editHistory σ i ++ [o] := by simp [history,tag]
      rw [hnext,hist]
      rw [hist] at hi'
      exact ⟨(low 128 le_rfl (by omega)).trans hx.1,
        (get 130 (Or.inr (by decide))).trans cnt,(get 131 (Or.inr (by decide))).trans len',
        (low 140 (by decide) (by omega)).trans hf,logFrame hi' log' (fun j hj _ _ _ => get j (Or.inr hj))⟩
    · funext j
      exact BitVec.eq_of_toNat_eq (low (high s j) (by unfold high; omega)
        (by unfold high; omega))

private theorem startService {w s k i pc fail : ℕ} {σ : List Op} {o : Op}
    {x : Config w} {R : Program} {η : ℕ → BitVec w} {I : Image w}
    {ed qu : ℕ → Program} {bad : Prop} {S S' B : ℝ}
    (idx : σ[i]? = some o) (hi : i < 4*s) (read : R[startPc 0 0]? = some (.read 0))
    (hpc : x.pc = pc)
    (code : At R pc ((if isQuery o then qu else ed) pc))
    (jump : isQuery o = true → fail = pc+(qu pc).length)
    (args : Args s k (textAt σ i).length o x) (h : cold s k (i+1) σ x.mem)
    (img : I (editHistory σ i) (textAt σ i) x.coinPos (slice s x.mem))
    (budget : S + ((200+1024*s : ℕ) : ℝ) ≤ S')
    (go : Service (if isQuery o then qu else ed) η I σ s k i o bad S B) :
    Attempt R η (full s I) σ s k (startPc 0 0) fail i o bad S' B x := by
  obtain ⟨t,pre,space,input,keep,next,outcome⟩ := go R pc x hpc code args img
  let y := run R η x t
  have length : (editHistory σ (i+1)).length ≤ 4*s := logLength.trans hi
  obtain ⟨hk,hn,ht,hf,log⟩ := recoverCold h length keep
  refine ⟨t,pre,?_,?_⟩
  · intro j hj
    exact addCells (space j hj) (liveBelow (s:=s) _) budget
  rcases outcome with ⟨out,hy,ho,ans,htime⟩ | ⟨κ,P,rfl,hbad,ho,dst,pat⟩
  · have done : IsCompleted R y := ⟨⟨0, hy.symm ▸ read⟩,input⟩
    exact Or.inl ⟨out,done,⟨hy,input,⟨hk,ht,hn⟩,length,log,hf,next⟩,ho,ans,htime⟩
  · have f : y.pc = fail := dst.trans (jump rfl).symm
    obtain ⟨words,h0,h1,h2,h16,h17,h31,h37,h51⟩ := pat
    have hist : editHistory σ (i+1) = editHistory σ i := by
      exact nextHistory idx
    refine Or.inr ⟨κ,P,rfl,hbad,ho,f,input,⟨hk,ht,hn⟩,?_,words,h0,h1,h2,h16,h17,h31,h37,h51,?_⟩
    · rw [← hist]; exact log
    · intro b ok
      have eq : slice s b = slice s y.mem := by
        funext j
        exact ok (high s j) (by unfold high; omega) (by unfold high; omega)
      refine ⟨length,logFrame length log (fun j hj _ _ free => congrArg BitVec.toNat (ok j hj free)),?_,?_⟩
      · rw [ok 140 (by decide) (by omega)]
        exact hf
      · rw [eq]; exact next

private def dilation :=
  max (((prep true).emit.size+2)*11) (((prep false).emit.size+2)*11)
private def widthNeeded := max NativeFallbackFits.fallbackWidth
  (max (8*((prep true).degree+1)) (8*((prep false).degree+1)))

private theorem timeBound (q : Bool) {n m t : ℕ} (ht : t ≤ ((prep q).emit.size+2)*n)
    (hn : n ≤ 11*(m+1)) : t ≤ dilation*(m+1) := by
  have h : ((prep q).emit.size+2)*11 ≤ dilation := by
    cases q
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine ht.trans ((Nat.mul_le_mul_left _ hn).trans ?_)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

private theorem widthBound (q : Bool) : 8*((prep q).degree+1) ≤ widthNeeded := by
  apply le_trans _ (le_max_right _ _)
  cases q
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem chargeFront {w : ℕ} {R : Program} {η : ℕ → BitVec w} {z : Config w}
    {s D j : ℕ} {S S' : ℝ} (h : LeReal (resident s z.mem) S)
    (space : usedCells (run R η z j) ≤ usedCells z + (j : ℕ∞))
    (bound : S + ((200+1024*s+128+D*(4*s+1) : ℕ) : ℝ) ≤ S') (hj : j ≤ D*(4*s+1)) :
    LeReal (usedCells (run R η z j)) S' := by
  refine addCells h (n:=200+1024*s+j) ?_ ?_
  · rw [Nat.cast_add,← add_assoc]
    exact space.trans (add_le_add_left (liveBelow z) _)
  · apply le_trans _ bound
    exact add_le_add_right (Nat.cast_le.mpr (by omega)) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem installEntry {c a A : ℝ} {e d : ℕ} {ed qu : ℕ → Program}
    (hc : 192 ≤ c) (engine : Index c e a ed qu A d) :
    Core c e a 0 0 (inject (prep false) ed) (inject (prep true) qu)
      (A+4096*(dilation+1 : ℝ)) (max d widthNeeded) := by
  obtain ⟨hA,fast⟩ := engine
  refine ⟨by positivity,?_⟩
  intro k hk s σ hseq low w hw
  let entry := startPc 0 0
  let edit := wrap false entry (inject (prep false) ed)
  let query := wrap true entry (extend entry (inject (prep true) qu))
  let R := machineOf 0 0 edit query
  let L := Real.logb 2 s
  let F := c^k * L^k / (Nat.factorial k : ℝ)
  let B := A+4096*(dilation+1 : ℝ)
  let S := A*s*F*L^e
  let S' := B*s*F*L^e
  let sc := s + maxLen k σ + maxWord σ
  have sm : d*Nat.clog 2 (sc+3) ≤ w := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hw
  obtain ⟨fault,I,tail,init,serve⟩ := fast k hk s σ hseq low w sm
  have large : widthNeeded * Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) hw
  have fd : NativeFallbackFits.fallbackWidth ≤ widthNeeded := le_max_left _ _
  have h2 := hseq.2.1
  have hks : k < s := (show k < 2 ^ k from Nat.lt_two_pow_self).trans_le h2
  have hs : 2 ≤ s := by omega
  have hr := capReplay hs (show s ≤ sc by unfold sc; omega)
  have length : maxLen k σ+k+1 ≤ 4*s+1 := by
    have := IndexGeometry.maxLen_le_three_scale k s σ hseq
    omega
  obtain ⟨hL,hF⟩ := scale (by linarith : 1 < c) hk h2
  have hH : 1 ≤ L^e := one_le_pow₀ hL
  refine ⟨fault,fun η => full s (I η),tail,fun _ => fullStable _,?_,?_,?_⟩
  · intro η z h _
    obtain ⟨_,hf,log,empty⟩ := highInit z h
    refine ⟨by simp,log,hf,?_⟩
    change I η [] [] 0 (fun j => z.mem (high s j))
    rw [empty]; exact init η
  · intro η es ts coins m h
    exact ⟨h.2.2.1,h.2.1.1⟩
  intro η i o v idx hv
  obtain ⟨atEntry,op⟩ := serve η i o idx
  have fit := native_fallback_fits_bounded k s σ w widthNeeded hk hseq fd large i o idx
  have hi := fit.index.2.1.trans_le hseq.2.2.1
  have on := hv.2.2.2.2.2.2
  have hvlow : LeReal (resident s v.mem) S := atEntry _ _ on
  have pad := absorbEntry dilation hA hs hF hH (chargePos k σ i)
  have hrm : S + ((200+1024*s : ℕ) : ℝ) ≤ S' :=
    le_trans (add_le_add_right (Nat.cast_le.mpr (by omega)) _) pad.1
  refine ⟨addCells hvlow (liveBelow v) hrm,?_⟩
  intro u hd coin hn pc z gate
  obtain ⟨read,wherePrep,whereCode,jump⟩ := entryLayout prep ed qu o
  have sliceEq : slice s z.mem = slice s v.mem := by
    funext j
    have hu : 128 ≤ high s j := by unfold high; omega
    exact (gate.mem _ (Or.inr hu) (by omega) (by omega)).trans (active hd hn _ hu)
  have hz : LeReal (resident s z.mem) S := by
    unfold resident
    rw [sliceEq]
    exact hvlow
  obtain ⟨n,d',hn',hm,ev,out,next⟩ := prepare fit length hi hks hr hv hd hn gate
  let cmd := prep (isQuery o)
  have wide := (Nat.mul_le_mul_right _ (widthBound (isQuery o))).trans large
  obtain ⟨t,ht,atEnd,ok,early,mem⟩ :=
    native_command_link cmd (room _) sc w wide (observe z) d' n ev R η pc z
      gate.pc wherePrep ⟨fun _ _ => rfl,rfl,rfl⟩
  let x := run R η z t
  obtain ⟨args,hcold,highEq⟩ := next x ok
  have limited := timeBound (isQuery o) ht hn'
  have spare : (t : ℝ) ≤ (dilation:ℝ)*(queryCharge k σ i+1) := by
    have h : (t : ℝ) ≤ (dilation:ℝ)*((spanOf o:ℝ)+1) := by exact_mod_cast limited
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (spanCharge k idx) _) (Nat.cast_nonneg _))
  have before : I η (editHistory σ i) (textAt σ i) x.coinPos (slice s x.mem) := by
    have eq : x.coinPos = v.coinPos := (mem t le_rfl).1.trans (gate.coins.trans coin)
    rw [eq,highEq]
    exact on
  refine prefixAttempt (t:=t) (y:=x) (A:=S') (B:=A*(F+queryCharge k σ i)*L^e) rfl
    (fun j hj => (early j hj).2.2) ?_ (ok.output.trans out) le_rfl
    ((add_le_add_left spare _).trans pad.2) ?_
  · intro j hj
    exact chargeFront hz (mem j hj).2 pad.1
      (hj.trans (limited.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1))))
  · refine startService idx hi read atEnd whereCode ?_ args hcold before hrm (op hn)
    intro q
    change pc + (inject (prep true) qu pc).length =
      pc + (prep (isQuery o)).emit.size + (qu (pc + (prep (isQuery o)).emit.size)).length
    rw [q]
    exact jump

end DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main.IndexEntry

theorem solution : ReplayArray.Spec := by
  obtain ⟨c,hc,e,H⟩ := private_index_service
  refine ⟨c,hc,e,?_⟩
  intro a ha
  obtain ⟨ed,qu,A,d,h⟩ := H a ha
  exact ⟨0,0,_,_,_,_,installEntry hc h⟩
