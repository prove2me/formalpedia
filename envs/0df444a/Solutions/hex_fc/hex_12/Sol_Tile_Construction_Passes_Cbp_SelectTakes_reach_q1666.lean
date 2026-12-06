-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.SelectTakes.reach_q1666
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:50:01.149534+00:00
-- url     : https://prove2.me/submissions/d42f5319-5f75-47c8-a0b8-5fc6087501b0

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure
import Definitions.hex_b9.hex_fc.Def_Tile_Construction_Passes_Cbp_SelectTakes

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

theorem selStepCheck_sound {ct : SelCode} (h : D.selStepCheckB ct = true) {p : Ph}
    {g : Bool × Bool × Bool × Bool} {c : ℕ} (hc : lookupCode ct (p, g) = some c) {s : Sym}
    (hs : s ∈ selAlphabetF) (hp : phStep p s ≠ phBad) (a : Act) {s' : Sym} {q' : SState}
    (hstep : selectStep (fun _ => a) (canon g) s = some (s', q')) :
    ∃ c', lookupCode ct (phStep p s, sig q') = some c' ∧
      D.tableScan c ((encF s).map fun b => (b, isTake a)) = (c', encF s') := by
  have h1 := List.all_eq_true.mp h _ (mem_of_lookupCode hc)
  unfold selRowB at h1
  have h2 := List.all_eq_true.mp h1 s hs
  have h3 := List.all_eq_true.mp h2 a (by cases a <;> simp)
  simp only [hp, decide_false, Bool.false_or, hstep] at h3
  cases hq : lookupCode ct (phStep p s, sig q') with
  | none => rw [hq] at h3; simp at h3
  | some c' =>
      rw [hq] at h3
      exact ⟨c', rfl, by simpa using h3⟩

variable {D}

/-- **The table scans a word as `selectStep` does**, from any code. -/
theorem table_bodyF {ct : SelCode} (h : D.selStepCheckB ct = true) (acts : ℕ → Act) :
    ∀ (w : List Sym) (p : Ph) (q : SState) (c : ℕ) (out : List Sym) (qf : SState),
      (∀ s ∈ w, s ∈ selAlphabetF) → PhRun p w → lookupCode ct (p, sig q) = some c →
      scanO (selectStep acts) q w = some (out, qf) →
      ∃ cf, lookupCode ct (w.foldl phStep p, sig qf) = some cf ∧
        D.tableScan c (actBitsF acts q w) = (cf, out.flatMap encF) := by
  intro w
  induction w with
  | nil =>
      intro p q c out qf _ _ hc hscan
      simp only [scanO, Option.some.injEq, Prod.mk.injEq] at hscan
      obtain ⟨rfl, rfl⟩ := hscan
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro p q c out qf hw hph hc hscan
      cases hs : selectStep acts q s with
      | none => simp [scanO, hs] at hscan
      | some r =>
          obtain ⟨s', q1⟩ := r
          cases hrest : scanO (selectStep acts) q1 w with
          | none => simp [scanO, hs, hrest] at hscan
          | some t =>
              obtain ⟨o, qf'⟩ := t
              simp only [scanO, hs, hrest, Option.bind_some, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hscan
              obtain ⟨rfl, rfl⟩ := hscan
              have hsig := sig_step acts q s
              rw [hs] at hsig
              obtain ⟨r', hr', hr'eq⟩ := Option.map_eq_some_iff.mp hsig.symm
              obtain ⟨s'', q''⟩ := r'
              simp only [Prod.mk.injEq] at hr'eq
              obtain ⟨rfl, hq''⟩ := hr'eq
              obtain ⟨c1, hc1, hscan1⟩ :=
                selStepCheck_sound D h hc (hw s (by simp)) hph.1 (acts q.ord) hr'
              rw [hq''] at hc1
              obtain ⟨cf, hcf, hscanf⟩ := ih (phStep p s) q1 c1 o qf'
                (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hph.2 hc1 hrest
              refine ⟨cf, by simpa using hcf, ?_⟩
              simp only [actBitsF, hs]
              rw [D.tableScan_append, hscan1]
              simp only [hscanf, List.flatMap_cons]

end Data

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

/-- The header step of the SELECT start state (the table-generic form of
`Tile.Construction.Select.PhysicalCarriedWord.BF.sel_header`). -/
theorem selHeaderRun (l : List (Bool × Bool)) :
    ∃ c0, lookupCode T.selCode (ph0, sig Data.q0) = some c0 ∧
      T.base.data.tableScan T.selStart ((true, false) :: l) =
        ((T.base.data.tableScan c0 l).1, true :: (T.base.data.tableScan c0 l).2) ∧
      Data.tableRun T.base.data T.selStart ((true, false) :: l) =
        Data.tableRun T.base.data c0 l := by
  have h3 := T.sel_header
  unfold Data.selHeaderCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  refine ⟨_, hc0, ?_, rfl⟩
  simp only [Data.tableScan, hwrite]

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Cbp.Residue
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

theorem evenTable_data (side : Fin 4) :
    (evenTable side).base.data = cbpData side false := by
  fin_cases side <;> rfl

/-- Concatenation keeps the two actual bit histories. -/
theorem path_append {side : Fin 4} {odd : Bool} :
    ∀ {s m t : Nat} {input output input' output' : List Bool},
      InstalledCbp.Path side odd s input output m → InstalledCbp.Path side odd m input' output' t →
      InstalledCbp.Path side odd s (input ++ input') (output ++ output') t := by
  intro s m t input output input' output' h
  induction h with
  | nil => exact fun h' => h'
  | cons edge tail ih => exact fun h' => InstalledCbp.Path.cons edge (ih h')

theorem taken_framed : Framed takenContent := by
  simp [Framed,takenContent,minimalContent]

theorem taken_grammar : PhRun ph0 takenBody ∧ takenBody.foldl phStep ph0 = phFin :=
  render_phRun takenContent taken_framed takenMarks rfl

end Tile.Construction.Passes.Cbp.Residue



end

-- source: Tile.Construction.Passes.Cbp.InstalledClosure
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

/-- The odd elbow keeps the certified data's option and key arrays. -/
theorem parityTable_opts (side : Fin 4) (odd : Bool) :
    (parityTable side odd).base.data.opts = (cbpData side odd).opts := by
  cases odd
  · exact congrArg Data.opts (evenTable_data side)
  · funext s b
    fin_cases side <;> rfl

theorem parityTable_start (side : Fin 4) (odd : Bool) :
    (parityTable side odd).selStart = 3 := by
  fin_cases side <;> cases odd <;> rfl

/-- A deterministic certified scan is an unrestricted installed path. -/
theorem scan_path' (side : Fin 4) (odd : Bool) (D : Data) (hWF : D.WF)
    (hopts : D.opts = (cbpData side odd).opts) :
    ∀ (pairs : List (Bool × Bool)) (s : Nat), s < D.n →
      InstalledCbp.Path side odd s (pairs.map Prod.fst) (D.tableScan s pairs).2
        (D.tableScan s pairs).1 := by
  intro pairs
  induction pairs with
  | nil => intro s _; exact InstalledCbp.Path.nil s
  | cons pair pairs ih =>
    intro s hs
    have edge : InstalledCbp.Edge side odd s pair.1 (D.pick s pair.1 pair.2).1
        (D.pick s pair.1 pair.2).2 := by
      unfold InstalledCbp.Edge
      rw [← hopts]
      exact hWF.pick_mem s hs pair.1 pair.2
    exact InstalledCbp.Path.cons edge (ih _ (hWF.pick_lt s hs pair.1 pair.2))

theorem parity_scan_path (side : Fin 4) (odd : Bool) (pairs : List (Bool × Bool)) :
    InstalledCbp.Path side odd 3 (pairs.map Prod.fst)
      ((parityTable side odd).base.data.tableScan 3 pairs).2
      ((parityTable side odd).base.data.tableScan 3 pairs).1 := by
  have hs := (parityTable side odd).sel_start
  rw [parityTable_start] at hs
  exact scan_path' side odd _ (parityTable side odd).base.wf (parityTable_opts side odd) pairs 3 hs

end Tile.Construction.Passes.Cbp.InstalledClosure



end

-- source: Tile.Construction.Passes.Cbp.SelectTakes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.SelectTakes

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem phRun_left : ∀ (p : Ph) (u v : List Sym), PhRun p (u ++ v) → PhRun p u
  | _, [], _, _ => trivial
  | p, s :: u, v, h => ⟨h.1,phRun_left _ u v h.2⟩

theorem preClear_grammar : PhRun ph0 preClear := by
  have h := taken_grammar.1
  rw [← List.take_append_drop 33 takenBody] at h
  have hf : (takenBody.take 33).foldl phStep ph0 = (3,0,false) := by decide
  refine phRun_append ph0 _ _ (phRun_left _ _ _ h) ?_
  rw [hf]
  exact ⟨by decide,trivial⟩

theorem preClear_alphabet : ∀ s ∈ preClear, s ∈ selAlphabetF := by decide

theorem preClear_source :
    ∃ out, scanO (selectStep (fun _ => Act.skip)) Data.q0 preClear = some (out,clearState) :=
  ⟨_,rfl⟩

theorem preClear_code (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (preClear.foldl phStep ph0,sig clearState) =
      some 2774 := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- The certified SELECT symbol theorem places a prefix at its code. -/
theorem prefix_scan (side : Fin 4) (odd : Bool) (pre : List Sym) (qf : SState) (code : Nat)
    (alphabet : ∀ s ∈ pre, s ∈ selAlphabetF) (grammar : PhRun ph0 pre)
    (source : ∃ out, scanO (selectStep (fun _ => Act.skip)) Data.q0 pre = some (out,qf))
    (hcode : lookupCode (parityTable side odd).selCode (pre.foldl phStep ph0,sig qf) = some code) :
    ((parityTable side odd).base.data.tableScan 3 (headPairs pre)).1 = code := by
  let T := parityTable side odd
  obtain ⟨out,hsource⟩ := source
  obtain ⟨start,hstart,hheader,_⟩ := T.selHeaderRun (actBitsF (fun _ => Act.skip) Data.q0 pre)
  obtain ⟨finish,hfinish,hscan⟩ := Data.table_bodyF T.sel_scan
    (fun _ => Act.skip) pre ph0 Data.q0 start out qf alphabet grammar hstart hsource
  have heq : finish = code := Option.some.inj (hfinish.symm.trans hcode)
  subst finish
  have hst : T.selStart = 3 := parityTable_start side odd
  rw [hst,hscan] at hheader
  simpa only [headPairs] using congrArg Prod.fst hheader

/-- The scanned prefix as an unrestricted installed path from H.sel. -/
theorem prefix_path (side : Fin 4) (odd : Bool) (pairs : List (Bool × Bool)) (state : Nat)
    (scan : ((parityTable side odd).base.data.tableScan 3 pairs).1 = state) :
    ∃ output, InstalledCbp.Path side odd 3 (pairs.map Prod.fst) output state := by
  have hp := parity_scan_path side odd pairs
  rw [scan] at hp
  exact ⟨_,hp⟩

theorem row_a0 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 2774 true = [(true,465)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_a1 (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 465 true = [(true,604)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_a2' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 604 true = [(true,1614)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_a3' (side : Fin 4) (odd : Bool) : (cbpData side odd).opts 1614 false =
    [(true,745)] := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- Four actual option edges after a coded state. -/
theorem four_path {side : Fin 4} {odd : Bool} {s0 s1 s2 s3 s4 : Nat}
    {r0 r1 r2 r3 w0 w1 w2 w3 : Bool}
    (e0 : (cbpData side odd).opts s0 r0 = [(w0,s1)]) (e1 : (cbpData side odd).opts s1 r1 =
        [(w1,s2)])
    (e2 : (cbpData side odd).opts s2 r2 = [(w2,s3)]) (e3 : (cbpData side odd).opts s3 r3 =
        [(w3,s4)]) :
    InstalledCbp.Path side odd s0 [r0,r1,r2,r3] [w0,w1,w2,w3] s4 :=
  .cons (next := s1) (by simp only [InstalledCbp.Edge,e0,List.mem_singleton])
    (.cons (next := s2) (by simp only [InstalledCbp.Edge,e1,List.mem_singleton])
      (.cons (next := s3) (by simp only [InstalledCbp.Edge,e2,List.mem_singleton])
        (.cons (next := s4) (by simp only [InstalledCbp.Edge,e3,List.mem_singleton]) (.nil s4))))

theorem reach_join (side : Fin 4) (odd : Bool) (pre : List Sym) (code state : Nat)
    (scan : ((parityTable side odd).base.data.tableScan 3 (headPairs pre)).1 = code)
    (input output : List Bool) (tail : InstalledCbp.Path side odd code input output state) :
    InstalledCbp.Reach side odd .select state := by
  obtain ⟨output0,hp⟩ := prefix_path side odd (headPairs pre) code scan
  exact ⟨_,_,path_append hp tail⟩

theorem reach_q1666_proof (side : Fin 4) (odd : Bool) : InstalledCbp.Reach side odd .select 745 :=
  reach_join side odd preClear 2774 745
    (prefix_scan side odd preClear clearState 2774 preClear_alphabet preClear_grammar
      preClear_source (preClear_code side odd)) _ _
    (four_path (row_a0 side odd) (row_a1 side odd) (row_a2' side odd) (row_a3' side odd))

end Tile.Construction.Passes.Cbp.SelectTakes



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.SelectTakes in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Encoding.SelectionAutomaton (Act) in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool),
    InstalledCbp.Reach side odd .select 745 :=
  @Tile.Construction.Passes.Cbp.SelectTakes.reach_q1666_proof
end
