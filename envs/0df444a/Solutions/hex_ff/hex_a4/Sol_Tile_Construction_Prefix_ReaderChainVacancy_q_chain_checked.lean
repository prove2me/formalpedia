-- Prove2me | solution 1 for Tile.Construction.Prefix.ReaderChainVacancy.q_chain_checked
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:59:20.93788+00:00
-- url     : https://prove2.me/submissions/faabbe6a-e51e-43c5-a0df-af8c1bd5f954

import Definitions.hex_1f.hex_1a.Def_Tile_Construction_Passes_SepFilter
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.SepFilter
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

theorem testBit_foldl_of_testBit (k : ℕ) : ∀ (L : List Cell) (m : ℕ), m.testBit k = true →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit k = true
  | [], _, h => h
  | _ :: L, _, h => testBit_foldl_of_testBit k L _ (by rw [Nat.testBit_or, h, Bool.true_or])

theorem testBit_foldl_of_mem : ∀ (L : List Cell) (m : ℕ) {c : Cell}, c ∈ L →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit (clashKey c) = true
  | _ :: L, _, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact testBit_foldl_of_testBit _ L _
          (by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])
      · exact testBit_foldl_of_mem L _ h

theorem testBit_clashMask {L : List Cell} {c : Cell} (h : c ∈ L) :
    (clashMask L).testBit (clashKey c) = true :=
  testBit_foldl_of_mem L 0 h

/-- Cells that clash have the same key. -/
theorem clashKey_eq {p q : Cell} (hy : p.2.1 = q.2.1) (hz : p.2.2 = q.2.2)
    (hx : (p.1 - q.1) % 32 = 0) : clashKey p = clashKey q := by
  have h : p.1 % 32 = q.1 % 32 := by omega
  simp only [clashKey, h, hy, hz]

/-- **`sepX` reduced to the cells that can clash.** -/
theorem sepX_of_filter {bad : ℤ → Bool} {L1 L2 : List Cell}
    (h : sepX bad (L1.filter fun p => (clashMask L2).testBit (clashKey p))
      (L2.filter fun q => (clashMask L1).testBit (clashKey q)) = true) :
    sepX bad L1 L2 = true := by
  unfold sepX at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  rw [List.all_eq_true]
  intro q hq
  by_cases hc : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hy, hz⟩, hx⟩, -⟩ := hc
    have hk := clashKey_eq hy hz hx
    have hp' : p ∈ L1.filter fun p => (clashMask L2).testBit (clashKey p) :=
      List.mem_filter.mpr ⟨hp, by rw [hk]; exact testBit_clashMask hq⟩
    have hq' : q ∈ L2.filter fun q => (clashMask L1).testBit (clashKey q) :=
      List.mem_filter.mpr ⟨hq, by rw [← hk]; exact testBit_clashMask hp⟩
    exact List.all_eq_true.mp (h p hp') q hq'
  · simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr hc

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Prefix.ReaderChainVacancyData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

/-- `sepX` splits over a concatenation of its first list: one fact per link. -/
theorem sepX_append_left (bad : ℤ → Bool) (A B L : List Cell) :
    sepX bad (A ++ B) L = (sepX bad A L && sepX bad B L) := by
  unfold sepX
  rw [List.all_append]

/-- The BACKWRITE link is its source polyline, read in order (no indexed lookups). -/
theorem backwrite_points :
    Tile.Construction.Passes.Lift.SemanticGeometry.backwrite =
      Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q => pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite,
      Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite,
        Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- A Q6SER station geometry against one CHAIN template, link by link: the station is the
concatenation of its source links (reader, store, double, return, LO, marker, BACKWRITE, guide,
fork), and each link is checked on its own. -/
theorem q_chain_links (b w tail trigger : Bool) (bad : ℤ → Bool) (L : List Cell)
    (hr : sepX bad ((([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)).map posCell) L = true)
    (hs : sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell) L =
        true)
    (hd : tail = true → sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map
        posCell) L = true)
    (hret : sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell) L =
        true)
    (hlo : sepX bad ([Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)].map posCell) L = true)
    (hm : tail = true → sepX bad (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell)
        L = true)
    (hbw : trigger = true → sepX bad ((Tile.Construction.Prefix.Backwrite.backwritePoints.map
      fun q => pos q.1 q.2.1 q.2.2).map posCell) L = true)
    (hg : sepX bad (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell) L = true)
    (hf : sepX bad ([pos 31 1 0].map posCell) L = true) :
    sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger).map
        posCell) L = true := by
  have hnil : sepX bad (([] : List (Position 3)).map posCell) L = true := rfl
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  simp only [List.map_append, sepX_append_left, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, ?_⟩, hret⟩, hlo⟩, ?_⟩, ?_⟩, hg⟩, hf⟩
  · cases tail
    · exact hnil
    · exact hd rfl
  · cases tail
    · exact hnil
    · exact hm rfl
  · cases trigger
    · exact hnil
    · rw [backwrite_points]; exact hbw rfl

/-- The BACKWRITE link of the trigger geometry against every CHAIN template, through the
clash filter (`sepX_of_filter`): only cells with a matching key are compared. -/
theorem q_chain_backwrite (k : CKind) :
    sepX (fun d => !qChainAllow 4 k d) ((Tile.Construction.Prefix.Backwrite.backwritePoints.map
      fun q => pos q.1 q.2.1 q.2.2).map posCell) (cellsK k) = true := by
  apply sepX_of_filter
  cases k <;> decide +kernel

/-- Geometry `0` against every CHAIN template, link by link. -/
theorem q_chain_g0 (k : CKind) :
    sepX (fun d => !qChainAllow 0 k d) ((Q6serGen.qgeom 0).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false false false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `1` against every CHAIN template, link by link. -/
theorem q_chain_g1 (k : CKind) :
    sepX (fun d => !qChainAllow 1 k d) ((Q6serGen.qgeom 1).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true true
  simp only [↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true true false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `2` against every CHAIN template, link by link. -/
theorem q_chain_g2 (k : CKind) :
    sepX (fun d => !qChainAllow 2 k d) ((Q6serGen.qgeom 2).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true false false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `3` against every CHAIN template, link by link. -/
theorem q_chain_g3 (k : CKind) :
    sepX (fun d => !qChainAllow 3 k d) ((Q6serGen.qgeom 3).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false true
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false true false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `4` against every CHAIN template, link by link. -/
theorem q_chain_g4 (k : CKind) :
    sepX (fun d => !qChainAllow 4 k d) ((Q6serGen.qgeom 4).map posCell) (cellsK k) = true := by
  rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
  cases k <;>
    exact q_chain_links false false false true _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun _ => q_chain_backwrite _)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `5` against every CHAIN template, link by link. -/
theorem q_chain_g5 (k : CKind) :
    sepX (fun d => !qChainAllow 5 k d) ((Q6serGen.qgeom 5).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false false true false _ _ (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `6` against every CHAIN template, link by link. -/
theorem q_chain_g6 (k : CKind) :
    sepX (fun d => !qChainAllow 6 k d) ((Q6serGen.qgeom 6).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
  simp only [↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true true true false _ _ (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Every Q6SER geometry misses every CHAIN template outside `qChainAllow`: one geometry at a
time (`q_chain_g0` … `q_chain_g6`), each taken apart into its source links. -/
theorem q_chain_checked_proof (g : Fin 7) (k : CKind) :
    sepX (fun d => !qChainAllow g k d) (qgCells g) (cellsK k) = true := by
  fin_cases g
  · exact q_chain_g0 k
  · exact q_chain_g1 k
  · exact q_chain_g2 k
  · exact q_chain_g3 k
  · exact q_chain_g4 k
  · exact q_chain_g5 k
  · exact q_chain_g6 k

end Tile.Construction.Prefix.ReaderChainVacancy



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.ReaderChainVacancy in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Passes.Declared in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Prefix.PrefixReader (q6serDriver) in
open Tile.Construction.Chain.Chain in
open Tile.Construction.Probe.Reset in
open Tile.Construction.Prefix.ReaderTriggerWord in
open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity) in
open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt) in
open Tile.Construction.Probe.Word (probeWord rowWord val) in
open Tile.Construction.Probe.RowReset (posCell pgCells) in
open Tile.Construction.Probe.LedgerChainSeparation (frameCell) in
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells) in
open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve) in
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial in
open Tile.Construction.Prefix.ReaderChainMaterial in
theorem solution :
    ∀ (g : Fin 7) (k : CKind),
    sepX (fun d => !qChainAllow g k d) (qgCells g) (cellsK k) = true :=
  @Tile.Construction.Prefix.ReaderChainVacancy.q_chain_checked_proof
end
