-- Prove2me | solution 2 for IntMul.Kappa.uniform_multiplier_sequence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T13:29:09.994448+00:00
-- url     : https://prove2.me/submissions/9b23db71-0629-4a89-8e6e-756283f13983
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_32.hex_d7.Def_BridgeLayout
import Definitions.hex_db.hex_c2.Def_BridgeV2_TMRule
import Definitions.hex_86.hex_bd.Def_BridgeV2_Represent
import Definitions.hex_a0.hex_8f.Def_BridgeV2_Step
import Definitions.hex_14.hex_74.Def_BridgeV2_Init
import Definitions.hex_98.hex_99.Def_BridgeV2_Output
import Definitions.hex_86.hex_57.Def_BridgeV2_Simulation
import Definitions.hex_ce.hex_19.Def_BridgeV2_Visits
import Definitions.hex_37.hex_49.Def_BridgeV2_Bound
import Definitions.hex_a7.hex_44.Def_BinUnique
import Theorems.hex_71.hex_85.Thm_OAI_Computability_NearSquareRoot_uniformIntegerMultiplication

noncomputable section

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bridge
open OAI.Computability.IntegerMultiplication.BridgeV2
open OAI.Computability.NearSquareRoot

namespace OAI.Computability.IntegerMultiplication.BridgeV2
open IntMul
open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
variable (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
variable (m : TM.Rule A Q I)
variable (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
variable (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank)

/-- Symbol written to outTape for output cell `p` (1-indexed). -/
def ums_outputSym (bit : Bool → A) (z : List Bool) (p : ℕ) : BSym A :=
  some (bit (z[p - 1]?.getD false), false)

/-- Absolute content of a loaded tape at a nonnegative address. -/
lemma ums_loaded_absolute (blank : A) (s : List A) (p : ℕ) :
    (Tape.loaded blank s).absolute (p : ℤ) = s[p]?.getD blank := by
  unfold Tape.absolute Tape.loaded
  simp

/-- The `whole` hypothesis determines every nonnegative address. -/
lemma ums_whole_absolute {blank : A} {s : List A} {T : Tape A}
    (hw : TM.whole blank s T) (p : ℕ) :
    T.absolute (p : ℤ) = s[p]?.getD blank := by
  rw [hw]
  exact ums_loaded_absolute blank s p

/-- Contents of the RHS bridge strip: address `(p : ℤ) - 1`. -/
lemma ums_whole_encAt {blank : A} {z : List Bool} {bit : Bool → A} {T : Tape A}
    (hw : TM.whole blank (z.map bit) T) (p : ℕ) (hp : 1 ≤ p) :
    encAt T p false = some ((z.map bit)[p - 1]?.getD blank, decide (p = 1)) := by
  unfold encAt encAddr
  rw [hw]
  have hcast : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
  rw [hcast]
  unfold Tape.absolute Tape.loaded
  simp

/-- The bridge cell under each active head reads exactly the OAI scanned symbol. -/
lemma ums_represent_scan (c : Config A Q I) (side : I → Bool) (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d) :
    (fun i => bcontent blank (d.cells (if side i then L.idxL i else L.idxR i)
      (d.head (if side i then L.idxL i else L.idxR i)))) =
    (fun i => (c.tape i).view 0) := by
  classical
  dsimp [Represent] at hRep
  rcases hRep with ⟨_, hR, hL, hsides⟩
  funext i
  cases hs : side i
  · have hh := (hsides i).2
    simp [hs] at hh ⊢
    rw [hh.1, hR i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bcontent_encAt]
    have hshead : headSide (c.tape i) = false := by rw [← (hsides i).1, hs]
    rw [← hshead, encAddr_headCell]
    exact (tape_view_zero_absolute (c.tape i)).symm
  · have hh := (hsides i).2
    simp [hs] at hh ⊢
    rw [hh.1, hL i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bcontent_encAt]
    have hshead : headSide (c.tape i) = true := by rw [← (hsides i).1, hs]
    rw [← hshead, encAddr_headCell]
    exact (tape_view_zero_absolute (c.tape i)).symm

/-- A halting OAI step transfers the bridge into control state 6, freezing cells/heads. -/
lemma ums_enter_state6 (c : Config A Q I) (side : I → Bool) (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d)
    (halt : m c.pc (fun i => (c.tape i).view 0) = none) :
    let d1 := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d
    d1.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (∀ j p, d1.cells j p = d.cells j p) ∧
    (∀ j, d1.head j = d.head j) := by
  classical
  let d1 := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d
  have hscan := ums_represent_scan L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d hRep
  have halt' : m c.pc (fun i => bcontent blank
      (d.cells (if side i then L.idxL i else L.idxR i)
        (d.head (if side i then L.idxL i else L.idxR i)))) = none := by
    rw [hscan, halt]
  have hstate : d.state = Sum.inl (c.pc, side) := by
    dsimp [Represent] at hRep
    exact hRep.1
  constructor
  · dsimp [d1, MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, halt']
  constructor
  · intro j p
    dsimp [d1, MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, halt']
  · intro j
    dsimp [d1, MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, halt']

/-- State 6 at cell 0: enter state 7, advance both the output strip and outTape heads. -/
lemma ums_state6_at_zero (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hstate : e.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = 0)
    (hzero : e.cells (L.idxR out) 0 = none) :
    let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
    e'.state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    e'.head (L.idxR out) = 1 ∧
    e'.head (L.outTape) = e.head (L.outTape) + 1 ∧
    (∀ j p, e'.cells j p = e.cells j p) := by
  classical
  let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
  have hOut : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).outTape = L.outTape :=
    mkBridge_outTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hzero, L.idxR_ne_one, hOut]
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hzero, L.idxR_ne_one, hOut]
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hzero, hOut]
    by_cases hnone : e.cells L.outTape (e.head L.outTape) = none <;> simp [hnone]
  · intro j p
    dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hzero, hOut]
    split_ifs <;> simp [Function.update] <;> (intro hp; subst p; simp_all)

/-- State 6 away from the boundary: keep state 6 and move the output-strip head left. -/
lemma ums_state6_at_pos (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (n : ℕ)
    (hstate : e.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = n + 1)
    (hcell : e.cells (L.idxR out) (n + 1) ≠ none) :
    let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
    e'.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    e'.head (L.idxR out) = n ∧
    (∀ j, j ≠ L.idxR out → e'.head j = e.head j) ∧
    (∀ j p, e'.cells j p = e.cells j p) := by
  classical
  let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hcell]
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hcell]
  constructor
  · intro j hj
    dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hcell, hj]
    (try by_cases hnone : e.cells j (e.head j) = none) <;> simp_all
  · intro j p
    dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hcell]
    split_ifs <;> simp [Function.update] <;> (intro hp; subst p; simp_all)

/-- State 6 rewinds the output strip from cell `n` to cell 0, then enters state 7 with
both relevant heads at cell 1. The strip's and outTape's cells are left untouched. -/
lemma ums_phase6_to_state7 (n : ℕ) (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hstate : e.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = n)
    (hcellsR : ∀ p, 1 ≤ p → p ≤ n → e.cells (L.idxR out) p ≠ none)
    (hzeroR : e.cells (L.idxR out) 0 = none)
    (hheadO : e.head (L.outTape) = 0) :
    let S := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)
    (S^[n + 1] e).state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (S^[n + 1] e).head (L.idxR out) = 1 ∧
    (S^[n + 1] e).head (L.outTape) = 1 ∧
    (∀ p, (S^[n + 1] e).cells (L.idxR out) p = e.cells (L.idxR out) p) ∧
    (∀ p, (S^[n + 1] e).cells (L.outTape) p = e.cells (L.outTape) p) := by
  classical
  induction n generalizing e with
  | zero =>
      have h0 : e.head (L.idxR out) = 0 := by simpa using hheadR
      have hs := ums_state6_at_zero L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
        e hstate h0 hzeroR
      rcases hs with ⟨hst, hhr, hho, hc⟩
      have hgoal :
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).state =
              (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).head (L.idxR out) = 1 ∧
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).head (L.outTape) = 1 ∧
          (∀ p, (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.idxR out) p = e.cells (L.idxR out) p) ∧
          (∀ p, (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.outTape) p = e.cells (L.outTape) p) := by
        refine ⟨hst, hhr, ?_, ?_, ?_⟩
        · rw [hho, hheadO]
        · intro p
          exact hc (L.idxR out) p
        · intro p
          exact hc (L.outTape) p
      simpa using hgoal
  | succ n ih =>
      have hcelln1 : e.cells (L.idxR out) (n + 1) ≠ none :=
        hcellsR (n + 1) (by omega) (by omega)
      have hs := ums_state6_at_pos L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
        e n hstate (by simpa [Nat.succ_eq_add_one] using hheadR) hcelln1
      rcases hs with ⟨hstate', hhead', hother', hcells'⟩
      have hcellsR' : ∀ p, 1 ≤ p → p ≤ n →
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.idxR out) p ≠ none := by
        intro p hp1 hpn
        rw [hcells' (L.idxR out) p]
        exact hcellsR p hp1 (by omega)
      have hzeroR' :
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.idxR out) 0 = none := by
        rw [hcells']
        exact hzeroR
      have hheadO' :
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).head (L.outTape) = 0 := by
        rw [hother' L.outTape (L.idxR_ne_one out).symm]
        exact hheadO
      have hrec := ih
        (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e)
        hstate' hhead' hcellsR' hzeroR' hheadO'
      rcases hrec with ⟨hst, hhr, hho, hcR, hcO⟩
      let S := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)
      have hgoal :
          (S^[n + 1] (S e)).state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
          (S^[n + 1] (S e)).head (L.idxR out) = 1 ∧
          (S^[n + 1] (S e)).head (L.outTape) = 1 ∧
          (∀ p, (S^[n + 1] (S e)).cells (L.idxR out) p = e.cells (L.idxR out) p) ∧
          (∀ p, (S^[n + 1] (S e)).cells (L.outTape) p = e.cells (L.outTape) p) := by
        refine ⟨hst, hhr, hho, ?_, ?_⟩
        · intro p
          rw [hcR p, hcells' (L.idxR out) p]
        · intro p
          rw [hcO p, hcells' (L.outTape) p]
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hgoal

/-- R-strip cell `p` holds the `p-1`-th output bit when `1 ≤ p ≤ z.length`. -/
lemma ums_whole_encAt_in {blank : A} {z : List Bool} {bit : Bool → A} {T : Tape A}
    (hw : TM.whole blank (z.map bit) T) (p : ℕ) (hp1 : 1 ≤ p) (hple : p ≤ z.length) :
    encAt T p false = some (bit (z.get ⟨p - 1, by omega⟩), decide (p = 1)) := by
  rw [ums_whole_encAt hw p hp1]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : p - 1 < z.length)]
  simp

/-- Past the output word the R-strip cell holds the blank marker. -/
lemma ums_whole_encAt_past {blank : A} {z : List Bool} {bit : Bool → A} {T : Tape A}
    (hw : TM.whole blank (z.map bit) T) (p : ℕ) (hp : z.length + 1 ≤ p) :
    bcontent blank (encAt T p false) = blank := by
  rw [ums_whole_encAt hw p (by omega)]
  have hge : z.length ≤ p - 1 := by omega
  have hnone : (z.map bit)[p - 1]? = none := by
    apply List.getElem?_eq_none
    simpa using hge
  simp [bcontent, hnone]

/-- State 7 copies one bit from the R strip to the output tape. -/
lemma ums_state7_write (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (p : ℕ) (b : Bool)
    (hstate : e.state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = p)
    (hheadO : e.head (L.outTape) = p)
    (hcontent : bcontent blank (e.cells (L.idxR out) p) = bit b)
    (hcellO : e.cells (L.outTape) p ≠ none) :
    let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
    e'.state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    e'.head (L.idxR out) = p + 1 ∧
    e'.head (L.outTape) = p + 1 ∧
    e'.cells (L.outTape) p = some (bit b, false) ∧
    (∀ q, q ≠ p → e'.cells (L.outTape) q = e.cells (L.outTape) q) ∧
    (∀ q, e'.cells (L.idxR out) q = e.cells (L.idxR out) q) := by
  classical
  let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
  have hOut : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).outTape = L.outTape :=
    mkBridge_outTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hbne : bit true ≠ bit false := fun h => Bool.noConfusion (hbit h)
  have hbne' : bit false ≠ bit true := fun h => hbne h.symm
  have hcellRnonnone : e.cells (L.idxR out) p ≠ none := by
    intro hn
    rw [hn] at hcontent
    simp [bcontent] at hcontent
    exact (hbitblank b) hcontent.symm
  cases b
  · constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hcontent, hcellRnonnone, hbne, hbne', L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hcontent, hcellRnonnone, hbne, hbne', L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hcellO, L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hcellO, L.idxR_ne_one]
    constructor
    · intro q hq
      dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hq, L.idxR_ne_one]
    · intro q
      dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, L.idxR_ne_one]
  · constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hcontent, hcellRnonnone, hbne, hbne', L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hcontent, hcellRnonnone, hbne, hbne', L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hcellO, L.idxR_ne_one]
    constructor
    · dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hcellO, L.idxR_ne_one]
    constructor
    · intro q hq
      dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, hq, L.idxR_ne_one]
    · intro q
      dsimp [e', MultitapeTM.step]
      rw [hstate]
      simp [bridgeDelta, hheadR, hheadO, hcontent, hcellRnonnone, hbne, hbne', hOut, L.idxR_ne_one]

/-- State 7 on a non-bit symbol: enter the halting state and freeze the configuration. -/
lemma ums_state7_halt (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (p : ℕ)
    (hstate : e.state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = p)
    (hnottrue : bcontent blank (e.cells (L.idxR out) p) ≠ bit true)
    (hnotfalse : bcontent blank (e.cells (L.idxR out) p) ≠ bit false) :
    let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
    e'.state = (Sum.inr 8 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (∀ j, e'.head j = e.head j) ∧
    (∀ j q, e'.cells j q = e.cells j q) := by
  classical
  let e' := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e
  constructor
  · dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hnottrue, hnotfalse]
  constructor
  · intro j
    dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hnottrue, hnotfalse]
  · intro j q
    dsimp [e', MultitapeTM.step]
    rw [hstate]
    simp [bridgeDelta, hheadR, hnottrue, hnotfalse]

/-- State 7 copies cells `s, s+1, ..., s+n-1` from the R strip to outTape. -/
lemma ums_phase7_copy (s n : ℕ) (c : Config A Q I) (z : List Bool)
    (e : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hs : 1 ≤ s)
    (hlimit : s + n ≤ z.length + 1)
    (hstate : e.state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9))
    (hheadR : e.head (L.idxR out) = s)
    (hheadO : e.head (L.outTape) = s)
    (hcellsR : ∀ p, 1 ≤ p → e.cells (L.idxR out) p = encAt (c.tape out) p false)
    (hcellsO : ∀ p, 1 ≤ p → e.cells (L.outTape) p ≠ none)
    (hwhole : TM.whole blank (z.map bit) (c.tape out)) :
    let S := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)
    (S^[n] e).state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (S^[n] e).head (L.idxR out) = s + n ∧
    (S^[n] e).head (L.outTape) = s + n ∧
    (∀ p, s ≤ p → p < s + n →
      (S^[n] e).cells (L.outTape) p = ums_outputSym bit z p) ∧
    (∀ p, (S^[n] e).cells (L.idxR out) p = e.cells (L.idxR out) p) ∧
    (∀ p, 1 ≤ p → (S^[n] e).cells (L.outTape) p ≠ none) ∧
    (∀ p, p < s → (S^[n] e).cells (L.outTape) p = e.cells (L.outTape) p) ∧
    (∀ p, s + n ≤ p → (S^[n] e).cells (L.outTape) p = e.cells (L.outTape) p) := by
  classical
  induction n generalizing e s with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hstate
      · simpa using hheadR
      · simpa using hheadO
      · intro p hps hplt
        omega
      · intro p
        rfl
      · simpa using hcellsO
      · intro p hp
        rfl
      · intro p hp
        rfl
  | succ n ih =>
      have hs_le : s ≤ z.length := by omega
      have hcontent : bcontent blank (e.cells (L.idxR out) s) = bit (z.get ⟨s - 1, by omega⟩) := by
        rw [hcellsR s hs]
        rw [ums_whole_encAt_in hwhole s hs hs_le]
        simp [bcontent]
      have hcellO : e.cells (L.outTape) s ≠ none := hcellsO s hs
      have hs' := ums_state7_write L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
        e s (z.get ⟨s - 1, by omega⟩) hstate hheadR hheadO hcontent hcellO
      rcases hs' with ⟨hstate', hheadR', hheadO', hwriteO, hotherO, hcellsR'⟩
      have hcellsO' : ∀ p, 1 ≤ p →
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.outTape) p ≠ none := by
        intro p hp
        by_cases hps : p = s
        · subst p
          rw [hwriteO]
          simp
        · rw [hotherO p hps]
          exact hcellsO p hp
      have hcellsR'' : ∀ p, 1 ≤ p →
          (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e).cells (L.idxR out) p = encAt (c.tape out) p false := by
        intro p hp
        rw [hcellsR' p, hcellsR p hp]
      have hrec := ih (s + 1)
        (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) e)
        (by omega) (by omega) hstate' hheadR' hheadO' hcellsR'' hcellsO'
      rcases hrec with ⟨hst, hhr, hho, houtcells, hRcells, hOnon, hbelow, habove⟩
      let S := MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)
      have hgoal :
          (S^[n] (S e)).state = (Sum.inr 7 : (Q × (I → Bool)) ⊕ Fin 9) ∧
          (S^[n] (S e)).head (L.idxR out) = s + Nat.succ n ∧
          (S^[n] (S e)).head (L.outTape) = s + Nat.succ n ∧
          (∀ p, s ≤ p → p < s + Nat.succ n →
            (S^[n] (S e)).cells (L.outTape) p = ums_outputSym bit z p) ∧
          (∀ p, (S^[n] (S e)).cells (L.idxR out) p = e.cells (L.idxR out) p) ∧
          (∀ p, 1 ≤ p → (S^[n] (S e)).cells (L.outTape) p ≠ none) ∧
          (∀ p, p < s → (S^[n] (S e)).cells (L.outTape) p = e.cells (L.outTape) p) ∧
          (∀ p, s + Nat.succ n ≤ p → (S^[n] (S e)).cells (L.outTape) p = e.cells (L.outTape) p) := by
        refine ⟨hst, ?_, ?_, ?_, ?_, hOnon, ?_, ?_⟩
        · rw [hhr]
          omega
        · rw [hho]
          omega
        · intro p hps hplt
          by_cases hpeq : p = s
          · subst p
            rw [hbelow s (by omega), hwriteO]
            simp [ums_outputSym, List.getElem?_eq_getElem (by omega : s - 1 < z.length)]
          · have hps1 : s + 1 ≤ p := by omega
            have hplt' : p < s + 1 + n := by omega
            simpa [ums_outputSym, List.getElem?_eq_getElem (by omega : p - 1 < z.length)] using houtcells p hps1 hplt'
        · intro p
          rw [hRcells p, hcellsR' p]
        · intro p hps
          rw [hbelow p (by omega), hotherO p (by omega)]
        · intro p hp
          rw [habove p (by omega), hotherO p (by omega)]
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hgoal

/-- Output-copy correctness. The extra hypotheses are the standard bridge invariants:
cell 0 of every tape holds `startSym`, the output tape is otherwise blank, and its head
still sits on cell 0 while the OAI simulation runs. -/
theorem ums_output_copy_correct
    (c : Config A Q I) (side : I → Bool)
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (z : List Bool)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d)
    (hwhole : TM.whole blank (z.map bit) (c.tape out))
    (halt : m c.pc (fun i => (c.tape i).view 0) = none)
    (hzeroR : d.cells (L.idxR out) 0 = none)
    (hzeroO : d.cells (L.outTape) 0 = none)
    (hheadO0 : d.head (L.outTape) = 0)
    (houtblank : ∀ p, 1 ≤ p → d.cells (L.outTape) p = (some (blank, false) : BSym A)) :
    ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[d.head (L.idxR out) + z.length + 2]
        (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d)).state =
          (Sum.inr 8 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[d.head (L.idxR out) + z.length + 2]
        (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d)).cells (L.outTape) =
          MultitapeTM.tapeOf (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)
            (z.map (fun b => if b then some (bit true, false) else some (bit false, false))) := by
  classical
  let BM := mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hstart : BM.startSym = (none : BSym A) := by
    simp [BM]
  have hblank : BM.blank = (some (blank, false) : BSym A) := by
    simp [BM]
  let S := MultitapeTM.step BM
  let d1 := S d
  let h0 := d.head (L.idxR out)
  have hstate0 : d.state = Sum.inl (c.pc, side) := by
    dsimp [Represent] at hRep
    exact hRep.1
  have hR : ∀ i p, 1 ≤ p → d.cells (L.idxR i) p = encAt (c.tape i) p false := by
    dsimp [Represent] at hRep
    exact hRep.2.1
  have h6in := ums_enter_state6 L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    c side d hRep halt
  have hstate1 : d1.state = (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9) := by
    simpa [d1, S, BM] using h6in.1
  have hc1 : ∀ j p, d1.cells j p = d.cells j p := by
    intro j p
    have := h6in.2.1 j p
    simpa [d1, S, BM] using this
  have hh1 : ∀ j, d1.head j = d.head j := by
    intro j
    have := h6in.2.2 j
    simpa [d1, S, BM] using this
  have hcellsR1 : ∀ p, 1 ≤ p → p ≤ h0 → d1.cells (L.idxR out) p ≠ none := by
    intro p hp1 hp2
    rw [hc1 (L.idxR out) p, hR out p hp1]
    simp [encAt]
  have hzeroR1 : d1.cells (L.idxR out) 0 = none := by
    rw [hc1]
    exact hzeroR
  have hheadO1 : d1.head (L.outTape) = 0 := by
    rw [hh1]
    exact hheadO0
  have h6 := ums_phase6_to_state7 L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    h0 d1 hstate1 (by simp [h0, hh1]) hcellsR1 hzeroR1 hheadO1
  let d2 := S^[h0 + 1] d1
  rcases h6 with ⟨hstate2, hheadR2, hheadO2, hcellsR2, hcellsO2⟩
  have hcellR2 : ∀ p, 1 ≤ p → d2.cells (L.idxR out) p = encAt (c.tape out) p false := by
    intro p hp
    rw [show d2.cells (L.idxR out) p = d1.cells (L.idxR out) p by simpa [d2, S, BM] using hcellsR2 p]
    rw [hc1 (L.idxR out) p, hR out p hp]
  have hcellO2 : ∀ p, 1 ≤ p → d2.cells (L.outTape) p ≠ none := by
    intro p hp
    rw [show d2.cells (L.outTape) p = d1.cells (L.outTape) p by simpa [d2, S, BM] using hcellsO2 p]
    rw [hc1 (L.outTape) p, houtblank p hp]
    simp
  have h7 := ums_phase7_copy L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    1 z.length c z d2 (by omega) (by omega) hstate2 hheadR2 hheadO2 hcellR2 hcellO2 hwhole
  let d3 := S^[z.length] d2
  rcases h7 with ⟨hstate3, hheadR3, hheadO3, houtcells, hRcells3, hOnon3, hbelow3, habove3⟩
  have hcontent3 : bcontent blank (d3.cells (L.idxR out) (1 + z.length)) = blank := by
    rw [hRcells3 (1 + z.length), hcellR2 (1 + z.length) (by omega)]
    exact ums_whole_encAt_past hwhole (1 + z.length) (by omega)
  have hnottrue : bcontent blank (d3.cells (L.idxR out) (1 + z.length)) ≠ bit true := by
    intro h
    rw [hcontent3] at h
    exact (hbitblank true) h.symm
  have hnotfalse : bcontent blank (d3.cells (L.idxR out) (1 + z.length)) ≠ bit false := by
    intro h
    rw [hcontent3] at h
    exact (hbitblank false) h.symm
  have h8 := ums_state7_halt L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    d3 (1 + z.length) hstate3 hheadR3 hnottrue hnotfalse
  let d4 := S d3
  have hstate4 : d4.state = (Sum.inr 8 : (Q × (I → Bool)) ⊕ Fin 9) := by
    simpa [d4, S, BM] using h8.1
  have hcells4 : ∀ j q, d4.cells j q = d3.cells j q := by
    intro j q
    have := h8.2.2 j q
    simpa [d4, S, BM] using this
  have hiter : S^[h0 + z.length + 2] d1 = d4 := by
    rw [show h0 + z.length + 2 = 1 + (z.length + (h0 + 1)) by omega]
    rw [Function.iterate_add_apply]
    simp only [Function.iterate_one]
    change S (S^[z.length + (h0 + 1)] d1) = S d3
    congr 1
    rw [Function.iterate_add_apply]
  change ((S)^[h0 + z.length + 2] d1).state = (Sum.inr 8 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    ((S)^[h0 + z.length + 2] d1).cells (L.outTape) =
      MultitapeTM.tapeOf BM (z.map (fun b => if b then some (bit true, false) else some (bit false, false)))
  refine ⟨?_, ?_⟩
  · simpa [S, BM, d1, hiter] using hstate4
  · have hcell0 : d3.cells (L.outTape) 0 = none := by
      rw [hbelow3 0 (by omega)]
      rw [show d2.cells (L.outTape) 0 = d1.cells (L.outTape) 0 by simpa [d2, S, BM] using hcellsO2 0]
      rw [hc1 (L.outTape) 0, hzeroO]
    have hword : ∀ p, d3.cells (L.outTape) p =
        MultitapeTM.tapeOf BM
          (z.map (fun b => if b then some (bit true, false) else some (bit false, false))) p := by
      intro p
      cases p with
      | zero =>
          rw [hcell0]
          simp [MultitapeTM.tapeOf, hstart]
      | succ k =>
          by_cases hk : k < z.length
          · have hv := houtcells (k + 1) (by omega) (by omega)
            rw [hv]
            have hget : (z.map bit)[k]? = some (bit (z.get ⟨k, hk⟩)) := by
              rw [List.getElem?_map, List.getElem?_eq_getElem hk]
              simp
            simp only [ums_outputSym, MultitapeTM.tapeOf]
            rw [show (k + 1) - 1 = k by omega]
            change some (bit (z[k]?.getD false), false) =
              ((z.map (fun b : Bool => if b then some (bit true, false) else some (bit false, false)))[k]?).getD BM.blank
            rw [List.getElem?_map, List.getElem?_eq_getElem hk]
            cases hb : z[k] <;> simp [hb]
          · have hv := habove3 (k + 1) (by omega)
            rw [hv]
            rw [show d2.cells (L.outTape) (k + 1) = d1.cells (L.outTape) (k + 1) by
              simpa [d2, S, BM] using hcellsO2 (k + 1)]
            rw [hc1 (L.outTape) (k + 1), houtblank (k + 1) (by omega)]
            have hnone : (z.map (fun b : Bool => if b then some (bit true, false) else some (bit false, false)))[k]? = none := by
              apply List.getElem?_eq_none
              simpa using hk
            simp [MultitapeTM.tapeOf, hnone, hblank]
    funext p
    rw [show ((S^[h0 + z.length + 2] d1).cells (L.outTape)) p = d4.cells (L.outTape) p by
      rw [hiter]]
    rw [hcells4 (L.outTape) p, hword p]

/-- When the OAI output-tape head is on the R side, the rewind length is exactly
`headCell (c.tape out)`, giving the step count `headCell + z.length + 2`. -/
lemma ums_repr_headR_eq_headCell (c : Config A Q I) (side : I → Bool)
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d)
    (hside : side out = false) :
    d.head (L.idxR out) = headCell (c.tape out) := by
  dsimp [Represent] at hRep
  have hh := (hRep.2.2.2 out).2
  simp [hside] at hh
  exact hh.1

end OAI.Computability.IntegerMultiplication.BridgeV2

set_option autoImplicit true

open IntMul

theorem solution :
    ∃ M : MultitapeTM,
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          MultipliesAt M n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by
  classical
  rcases OAI.Computability.NearSquareRoot.uniformIntegerMultiplication with
    ⟨A, Q, I, finA, finQ, finI, bit, sep, blank, inp, out, start, m, W, S,
      hbit, hmark, hsepblank, hWspec, hWgreat, hall⟩
  letI : Finite A := finA
  letI : Finite Q := finQ
  letI : Finite I := finI
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype I := Fintype.ofFinite I
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq Q := Classical.decEq Q
  letI : DecidableEq I := Classical.decEq I
  have hbitsep : ∀ b : Bool, bit b ≠ sep := fun b => (hmark b).1
  have hbitblank : ∀ b : Bool, bit b ≠ blank := fun b => (hmark b).2
  let L : Layout I := ⟨Fintype.equivFin I⟩
  let M : MultitapeTM :=
    BridgeV2.mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  let Sfunc := MultitapeTM.step M
  let initCfg := MultitapeTM.initCfg (M := M)
  have hM_bitSym : M.bitSym = fun b : Bool => if b then some (bit true, false) else some (bit false, false) := by
    funext b
    cases b <;> simp [M, BridgeV2.mkBridge_bitSym L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank]
  have hM_qHalt : M.qHalt = (Sum.inr 8 : (Q × (I → Bool)) ⊕ Fin 9) := by
    simp [M]
  rcases hWspec with ⟨δ, hδ, hWevent⟩

  have run :
      ∀ n : ℕ, 1 ≤ n → ∀ x y : List Bool, x.length = n → y.length = n →
        ∃ t : ℕ,
          (t : ℝ) ≤ (W n : ℝ) + ((S : ℝ) + 6) * (n : ℝ) + 11 ∧
          M.HaltsWithOutput x y t (IntMul.bin (2 * n) (IntMul.val x * IntMul.val y)) := by
    intro n hn x y hx hy
    have hnpos : 0 < n := by omega
    rcases hall n hnpos x y hx hy with
      ⟨t, finish, z, htr0, hstop, hwhole, hzlen, hbitval, hvis0⟩
    let initO := oaiInit start inp bit sep blank x y
    have htr : Trace (TM.advance m) initO t finish := by
      simpa [initO, oaiInit, initialConfig] using htr0
    have hvis : VisitsAtMost m initO t (S * n) := by
      simpa [initO, oaiInit, initialConfig] using hvis0
    have hinitpos : (initO.tape out).pos = 0 := by
      rfl
    have hboundPos : Int.natAbs (finish.tape out).pos + 1 ≤ S * n :=
      VisitsAtMost_pos_bound m initO t (S * n) hvis (le_rfl) htr out hinitpos
    have hstopM : m finish.pc (fun i => (finish.tape i).view 0) = none := by
      simpa [TM.advance] using hstop
    let N : ℕ := 2 * (x.length + y.length) + 8
    let d0 : M.Cfg := M.initCfg x y
    let D : M.Cfg := (Sfunc^[N + t]) d0
    rcases BridgeV2.simulate_trace_halt (L:=L) (bit:=bit) (sep:=sep) (blank:=blank)
        (inp:=inp) (out:=out) (start:=start) (m:=m) (hbit:=hbit)
        (hbitsep:=hbitsep) (hbitblank:=hbitblank) (hsepblank:=hsepblank)
        x y t finish htr hstop with ⟨side, hRep, hInv, hD6, hInv6⟩
    rcases hInv with ⟨hzeroR, hzeroO, hheadO0, houtblank⟩
    have hRhead : D.head (L.idxR out) ≤ S * n := by
      by_cases hs : headSide (finish.tape out) = false
      · simpa [M, D, Sfunc] using
          (Represent_headR_le_cells L bit sep blank inp out start m hbit hbitsep
            hbitblank hsepblank finish side D hRep (S * n) out hboundPos hs)
      · have hs' : headSide (finish.tape out) = true := Bool.eq_true_of_not_eq_false hs
        simpa [M, D, Sfunc] using
          (Represent_headR_le_cells_of_headSide_true L bit sep blank inp out start m
            hbit hbitsep hbitblank hsepblank finish side D hRep (S * n) out hboundPos hs')
    have hout := ums_output_copy_correct L bit sep blank inp out start m hbit hbitsep hbitblank
      hsepblank finish side D z hRep hwhole hstopM hzeroR hzeroO hheadO0 houtblank
    let u : ℕ := D.head (L.idxR out) + z.length + 2
    let tTot : ℕ := N + t + 1 + u
    have htW : t ≤ W n := by
      exact (hWgreat n hnpos).2 ⟨x, y, hx, hy, finish, htr0, hstop⟩
    have htTotNat : tTot ≤ W n + (S + 6) * n + 11 := by
      dsimp [tTot, u, N]
      nlinarith
    have hcfg : (Sfunc^[tTot]) d0 = (Sfunc^[u]) (Sfunc D) := by
      dsimp [tTot]
      rw [show N + t + 1 + u = u + (N + t + 1) by omega]
      rw [Function.iterate_add_apply]
      congr 1
      dsimp [D]
      exact (Function.iterate_succ_apply Sfunc (N + t) d0).symm.trans
        (Function.iterate_succ_apply' Sfunc (N + t) d0)
    have hzbin : z = IntMul.bin (2 * n) (IntMul.val x * IntMul.val y) := by
      apply eq_bin_of_length_bitValue hzlen
      simpa [IntMul.val, OAI.Computability.IntegerMultiplication.bitValue] using hbitval
    have hword :
        z.map (fun b => if b then some (bit true, false) else some (bit false, false)) =
          (IntMul.bin (2 * n) (IntMul.val x * IntMul.val y)).map M.bitSym := by
      rw [hzbin, hM_bitSym]
    refine ⟨tTot, ?_, ?_⟩
    · exact_mod_cast htTotNat
    · constructor
      · rw [hcfg, hM_qHalt]
        exact hout.1
      · rw [hcfg]
        simpa only [u, M, Sfunc, hword, mkBridge_outTape] using hout.2

  refine ⟨M, ?_, ?_⟩
  · intro n hn
    refine ⟨(W n : ℝ) + ((S : ℝ) + 6) * (n : ℝ) + 11, ?_⟩
    intro x y hx hy
    rcases run n hn x y hx hy with ⟨t, ht, hhalt⟩
    exact ⟨t, ht, hhalt⟩
  · intro j hj
    refine ⟨(S : ℝ) + 18, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1,
      eventual_linear_overhead_bound W S δ hδ hWevent j hj] with n hn hbound
    intro x y hx hy
    rcases run n hn x y hx hy with ⟨t, ht, hhalt⟩
    exact ⟨t, le_trans ht hbound, hhalt⟩
