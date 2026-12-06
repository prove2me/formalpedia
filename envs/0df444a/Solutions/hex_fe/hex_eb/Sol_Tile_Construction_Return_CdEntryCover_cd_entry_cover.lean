-- Prove2me | solution 1 for Tile.Construction.Return.CdEntryCover.cd_entry_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:10:52.842513+00:00
-- url     : https://prove2.me/submissions/a967800d-7e96-4a60-9102-a4d1b78ef0e1

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

theorem cdOff_konn (k : ℕ) :
    Position.translate (cdOff k) (P (konnC + sh k)) =
      Tile.Construction.Return.Generated.cellPos konnR.cell := by
  funext i
  fin_cases i <;> simp [Position.translate, cdOff, P, konnC, sh, konnR,
    Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
    Tile.Construction.Return.Generated.Entry.cell]

end Native

end

end Tile.Construction.Return.CdNativeJ



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Return.WriterHead
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.WriterHead

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell JobMode Tile3)

open Tile.Construction.Chain.Chain (walkMoves route pm mtail atL atE col cellPos Entry.cell mv)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

/-- Every piece of a piece list contributes its moves to the route. -/
theorem pm_sub_route : ∀ {pl : List (CKind × ℤ)} {x : CKind × ℤ}, x ∈ pl →
    ∀ m ∈ pm x, m ∈ route pl
  | [], _, h, _, _ => by simp at h
  | y :: r, x, h, m, hm => by
    rw [show route (y :: r) = pm y ++ route r from rfl, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hm
    · exact Or.inr (pm_sub_route h m hm)

theorem he_mem_mtail : ∀ i : ℕ, ((.HE : CKind), (1 : ℤ)) ∈ mtail i
  | 0 => by simp [mtail]
  | i + 1 => List.mem_cons_of_mem _ (he_mem_mtail i)

/-- Entry `47` of the working-reset head template. -/
theorem he_entry47 : (chainTmpl .HE)[47]? = some ((-33), 20, (-1), 106388) := rfl

/-- **The writer-head cell `(-1, 20, -1)` (chain frame) is a cell of the chain**, for every
`C M`: entry `47` of `HE@1`. -/
theorem head_cell_mem_walk (C M : ℕ) :
    ∃ m ∈ walkMoves C M, m.1 = Tile.Checker.TreeStock.pos (-1) 20 (-1) := by
  have he : ((-33), 20, (-1), 106388) ∈ chainTmpl .HE := List.mem_of_getElem? he_entry47
  have hx : ((.HE : CKind), (1 : ℤ)) ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (Tile.Construction.Chain.Chain.qtail 2 C ++
        Tile.Construction.Chain.Chain.wtail C M))) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (he_mem_mtail C)))
  refine ⟨Tile.Construction.Chain.Chain.dec (atE (col 1) ((-33), 20, (-1), 106388)),
    pm_sub_route hx _ ?_, ?_⟩
  · exact List.mem_map_of_mem (List.mem_map_of_mem he)
  · show cellPos (Entry.cell (atE (col 1) ((-33), 20, (-1), 106388))) = _
    funext i
    fin_cases i <;> simp [cellPos, Entry.cell, atE, col, Tile.Checker.TreeStock.pos]

open Tile.Construction.Probe.RowsRegionalComplete (completeSchedule)

open Tile.Construction.Probe.RowsAllCuts (entrySchedule)

end Tile.Construction.Return.WriterHead



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A source registered in a tower of height `rank c` is the source of a registration strictly
earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem seen_of_reg (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    {s : AuthSource code hcode hseed} (h : Reg T s) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = s := by
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨a, hc ▸ ha, hs⟩

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

section Receiver

variable {ctx : ReceiverContext code}

/-- Phase bounds: probe rows are at most `height`, reset rows below it. -/
theorem rPhase_bound (R : ReceiverRole hcode hseed ctx) :
    (∀ r i, R = .probe r i → r.val ≤ ctx.height) ∧ (∀ r i, R = .reset r i → r.val <
        ctx.height) := by
  refine ⟨fun r i _ => Nat.lt_succ_iff.mp r.isLt, fun r i _ => r.isLt⟩

/-- **The keys determine the role.** -/
theorem key_inj {R R' : ReceiverRole hcode hseed ctx} (hp : rPhase R' = rPhase R)
    (hc : rCol R' = rCol R) (hi : rIdx R' = rIdx R) : R' = R := by
  have hb' := rPhase_bound R'
  have hb := rPhase_bound R
  cases R' with
  | q6 c' i' =>
    cases R with
    | q6 c i =>
      simp only [rCol, rIdx] at hc hi
      obtain rfl : c' = c := Fin.ext hc
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | chain i' =>
    cases R with
    | chain i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | probe r' i' =>
    have hr' := hb'.1 r' i' rfl
    cases R with
    | probe r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | reset r' i' =>
    have hr' := hb'.2 r' i' rfl
    cases R with
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | _ => (try simp only [rPhase] at hp) <;> omega
  | apex i' =>
    cases R with
    | apex i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | claim =>
    cases R with
    | claim => rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | ret i' =>
    cases R with
    | ret i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | cd i' =>
    cases R with
    | cd i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega

/-- `q6 0 0` is the minimum of the order. -/
theorem not_before_q6_zero {R' : ReceiverRole hcode hseed ctx}
    {c : Fin ctx.original.bits.length} {i : Fin (ctx.q6Moves c).length}
    (hc : c.val = 0) (hi : i.val = 0) : ¬ RBefore R' (.q6 c i) := by
  intro h
  (try simp only [RBefore, rPhase, rCol, rIdx, hc, hi, true_and, and_true, true_or, or_true]
          at h) <;> omega

/-- **Every receiver edge is a cover of the source order.** -/
theorem edge_cover {R₀ R : ReceiverRole hcode hseed ctx} (e : ReceiverEdge R₀ R)
    (R' : ReceiverRole hcode hseed ctx) (h : RBefore R' R) : R' = R₀ ∨ RBefore R' R₀ := by
  have hb := rPhase_bound R'
  -- keys equal ⇒ equal
  suffices hk : (rPhase R' = rPhase R₀ ∧ rCol R' = rCol R₀ ∧ rIdx R' = rIdx R₀) ∨
      RBefore R' R₀ by
    rcases hk with ⟨h1, h2, h3⟩ | hk
    · exact Or.inl (key_inj h1 h2 h3)
    · exact Or.inr hk
  cases e with
  | q6 c i j next =>
    ((
        ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                  at h ⊢) <;> omega)))
  | q6Column c d i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | q6Chain c i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have := c'.isLt
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | chain i j next =>
    cases R' <;> ((
                     ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                               at h ⊢) <;> omega)))
  | chainProbe i row j last zero first =>
    cases R' with
    | chain i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probe row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeReset row reset i j same last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | reset row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | resetProbe reset row i j next last first =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = reset.val
      · obtain rfl : r = reset := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeApex row i apex terminal last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have hr := hb.1 r i' rfl
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      have hr := hb.2 r i' rfl
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | apex i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | apex i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claim i tip =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | apex i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claimRet i first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | ret i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | retCd i j last first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | ret i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | cd i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))

/-- The parent registration of a registered receiver role other than `q6 0 0` is a receiver
role of the same context along a `ReceiverEdge`. -/
theorem receiver_parent (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R) :
    (∃ (c : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves c).length),
      c.val = 0 ∧ i.val = 0 ∧ R = .q6 c i) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a)
      (R₀ : ReceiverRole hcode hseed ctx),
      (T.1 p (lt_trans hp ha)).source = .receiver ctx R₀ ∧ ReceiverEdge R₀ R := by
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · left
    rw [hs] at hinit
    cases R with
    | q6 c i =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := hinit
      exact ⟨c, i, hc, hi, rfl⟩
    | _ => exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiver _ before _ edge => exact Or.inr ⟨p, hp, before, hps, edge⟩
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact Or.inl ⟨column, index, firstColumn, first, rfl⟩

/-- **Receiver PathAnc.** Every role earlier than a registered role of the same receiver
context is registered. -/
theorem receiver_pathAnc_aux (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : ReceiverRole hcode hseed ctx), (T.1 a ha).source = .receiver ctx R →
      ∀ R' : ReceiverRole hcode hseed ctx, RBefore R' R → Reg T (.receiver ctx R') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R hs R' hR'
  rcases receiver_parent T a ha R hs with ⟨c, i, hc, hi, rfl⟩ | ⟨p, hp, R₀, hp0, edge⟩
  · exact (not_before_q6_zero hc hi hR').elim
  · rcases edge_cover edge R' hR' with rfl | hlt
    · exact ⟨p, _, hp0⟩
    · exact ih (history.rank p) (hk ▸ hp) p _ rfl R₀ hp0 R' hlt

theorem receiver_pathAnc (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R)
    (R' : ReceiverRole hcode hseed ctx) (hR' : RBefore R' R) : Reg T (.receiver ctx R') :=
  receiver_pathAnc_aux T _ a ha rfl R hs R' hR'

/-- **Entry PathAnc.** For the next occurrence `c` (rank `n`, not yet in the tower) with a
receiver registration and its `EdgeData`, every role earlier than its role is the source of a
registration strictly earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem entry_receiver_seen (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (R' : ReceiverRole hcode hseed ctx)
    (hR' : RBefore R' R) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = .receiver ctx R' := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed x =>
    have hinit := hseedC x href
    rw [hreg] at hinit
    cases R with
    | q6 col i =>
      obtain ⟨-, -, -, -, -, -, -, -, hcol, hi⟩ := hinit
      exact (not_before_q6_zero hcol hi hR').elim
    | _ => exact (hinit : False).elim
  | birth m =>
    obtain ⟨p, hp, -, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      rcases edge_cover edge R' hR' with rfl | hlt
      · exact ⟨p, hp, hps⟩
      · exact seen_of_reg T c hc (receiver_pathAnc T p (hc ▸ hp) before hps R' hlt)
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact (not_before_q6_zero firstColumn first hR').elim

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Select.StopCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.ChainSourceWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Select.ChainSourceWriters

set_option autoImplicit false

namespace Tile.Construction.Select.ChainGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Exact source concatenation, without assuming any placement occurred. -/
theorem route_append (side : Fin 4) (before after :
    List (Tile.Construction.Prefix.Q6serGen.CKind × Int)) :
    Tile.Construction.Prefix.ProbeTailDrivers.routeS side (before ++ after) =
      Tile.Construction.Prefix.ProbeTailDrivers.routeS side before ++
          Tile.Construction.Prefix.ProbeTailDrivers.routeS side after := by
  induction before with
  | nil => rfl
  | cons piece before ih =>
    simp only [List.cons_append, Tile.Construction.Prefix.ProbeTailDrivers.routeS, ih,
        List.append_assoc]

/-- A literal component split and local ordinal determine an actual index
in the unchanged receiver CHAIN source list, retaining the entire move. -/
theorem chain_component_index (context : ReceiverContext code)
    (kind : Tile.Construction.Prefix.Q6serGen.CKind) (column : Int) (ordinal : Nat)
    (before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int))
    (pieces : receiverChainPieces context = before ++ (kind, column) :: after)
    (move : StringMove)
    (slot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (kind, column))[ordinal]? =
        some move) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context kind column ordinal index ∧
        context.chainMoves.get index = (context.place move.1, move.2) := by
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  have atIndex : context.chainMoves[(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
      before).length +
      ordinal]? = some (context.place move.1, move.2) := by
    unfold ReceiverContext.chainMoves Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
    change ((Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
        (receiverChainPieces context)).map
      (fun m => (context.place m.1, m.2)))[
        (Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal]? =
            _
    rw [pieces, route_append]
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.routeS, List.getElem?_map]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left bound, slot]
    rfl
  have fullBound := (List.getElem?_eq_some_iff.mp atIndex).1
  let index : Fin context.chainMoves.length :=
    ⟨(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal,
        fullBound⟩
  have moveEq : context.chainMoves.get index = (context.place move.1, move.2) := by
    rw [List.get_eq_getElem, List.getElem_eq_iff]
    exact atIndex
  exact ⟨index, ⟨before, after, pieces, rfl, move, slot, moveEq⟩, moveEq⟩

end Tile.Construction.Select.ChainGeometry

namespace Tile.Construction.Select.StopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Select.StopCover



end

-- source: Tile.Construction.Probe.ReceiverEntryParents
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ReceiverEntryParentGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.PredCell

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Driver (Driver)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem last_projection_append {α β : Type} (f : α → β)
    (left right : List α) {point : β}
    (h : right.getLast?.map f = some point) :
    (left ++ right).getLast?.map f = some point := by
  rw [List.getLast?_append]
  cases hr : right.getLast? with
  | none => simp [hr] at h
  | some entry => simpa [hr] using h

theorem ret_walk_last_position (width height : Nat) :
    ((Tile.Construction.Return.WinnerReturnForced.mv
        (Tile.Construction.Return.WinnerReturnForced.walk width height)).getLast?).map Prod.fst =
      some
          (Tile.Construction.Return.Generated.cellPos
          Tile.Construction.Return.CdNativeJ.konnR.cell) := by
  unfold Tile.Construction.Return.WinnerReturnForced.walk
      Tile.Construction.Return.WinnerReturnForced.mv
  simp only [List.map_append]
  apply last_projection_append
  rfl

theorem retMoves_last_position (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).getLast?).map Prod.fst =
        some (cdParent hcode hseed context) := by
  have h := congrArg (Option.map (context.retFrame hcode hseed).ρ)
    (ret_walk_last_position context.retWidth context.height)
  have hp : (context.retFrame hcode hseed).ρ
      (Tile.Construction.Return.Generated.cellPos Tile.Construction.Return.CdNativeJ.konnR.cell) =
          cdParent hcode hseed context := by
    unfold cdParent ReceiverContext.cdPlace
    rw [Tile.Construction.Return.CdNativeJ.cdOff_konn]
  rw [Option.map_some, hp] at h
  simpa only [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR,
      List.getLast?_map,
    Option.map_map, Function.comp_def, Tile.Construction.Passes.Choice.mapMoveR] using h

end

end Tile.Construction.Probe.ReceiverEntryParentGeometry



end

-- source: Tile.Construction.Select.ExitCapCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitCapGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.ChainGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A demanded existing M component is retained in the original recursion. -/
theorem mtail_middle : ∀ (n column : Nat), column ≤ n →
    ∃ before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
      Tile.Construction.Chain.Chain.mtail n = before ++ (.M, (column : Int)) :: after
  | 0, column, bound => by
      have zero : column = 0 := by omega
      subst column
      exact ⟨[], [(.HE, 1)], rfl⟩
  | n+1, column, bound => by
      by_cases last : column = n+1
      · subst column
        exact ⟨[], Tile.Construction.Chain.Chain.mtail n, rfl⟩
      · obtain ⟨before, after, pieces⟩ := mtail_middle n column (by omega)
        exact ⟨(.M, ((n+1 : Nat) : Int)) :: before, after, by
          simp only [Tile.Construction.Chain.Chain.mtail, pieces, List.cons_append]⟩

/-- Two fixed projections of existing source components, without stock search. -/
theorem middle_exit_get (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.M, column)).map Prod.fst)[27]? =
      some (pos (32 * column + 31) 19 0) := by rfl

/-- Exact M27 source index, full move and position at the demanded column. -/
theorem middle_component (context : ReceiverContext code) (column : Nat)
    (bound : column ≤ context.C) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .M (column : Int) 27 index ∧
        (context.chainMoves.get index).1 =
          context.place (pos (32 * (column : Int) + 31) 19 0) := by
  obtain ⟨pre, post, split⟩ := mtail_middle context.C column bound
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
    [(.P, (context.C : Int)+2), (.F, (context.C : Int)+1)] ++ pre
  let after := post ++
    (Tile.Construction.Chain.Chain.qtail 2 context.C ++
        Tile.Construction.Chain.Chain.wtail context.C context.M)
  have pieces : receiverChainPieces context = before ++ (.M, (column : Int)) :: after := by
    dsimp only [receiverChainPieces, before, after]
    rw [split]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have slot := middle_exit_get context.side (column : Int)
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side
      (.M, (column : Int)))[27]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (32 * (column : Int)+31) 19 0 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .M (column : Int) 27 before after pieces move hslot
    exact ⟨index, writer, by rw [moveEq]; exact congrArg context.place position⟩

end Tile.Construction.Select.ExitCapGeometry

namespace Tile.Construction.Select.ExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Select.ExitCapCover



end

-- source: Tile.Construction.Probe.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Probe.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase entry_receiver_seen)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A cell of the numeric CHAIN walk is the site of an actual CHAIN role. -/
theorem chain_role_of_walk (ctx : ReceiverContext code) (point : Position 3)
    (h : point ∈ (Tile.Construction.Chain.Chain.walkMoves ctx.C ctx.M).map Prod.fst) :
    ∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.walkMovesS_pos ctx.side] at h
  obtain ⟨mv, hmv, hpos⟩ := List.mem_map.mp h
  have hm : (ctx.place mv.1, mv.2) ∈ ctx.chainMoves := by
    unfold ReceiverContext.chainMoves
    exact List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A permitted earlier receiver role at the need site is an actual recipe whose writer is
registered strictly before the entry. -/
theorem receiver_cover_of_before {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (phase : ReceiverPhase ctx) (need : Need)
    (R' : ReceiverRole hcode hseed ctx) (hallowed : receiverWriter phase R')
    (hbefore : RBefore R' R) (hsite : R'.move.1 = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx phase) need) := by
  obtain ⟨a, ha, hs⟩ := entry_receiver_seen T c hc reg hedge R hreg R' hbefore
  exact ⟨{ recipe := .receiver ctx phase need R' hallowed hsite
           writer := fun s hs' => by
             change some (AuthSource.receiver ctx R') = some s at hs'
             cases hs'
             exact ⟨a, ha, hs⟩
           auxiliary := fun s hs' => by
             change s ∈ ([] : List (AuthSource code hcode hseed)) at hs'
             simp only [List.not_mem_nil] at hs' }⟩

end

end Tile.Construction.Probe.EntryCover



end

-- source: Tile.Construction.Return.RetEntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Construction.Probe.EntryCover

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The RET frame is the receiver lane translated by `retBase`. -/
theorem retFrame_place (ctx : ReceiverContext code) (p : Position 3) :
    (ctx.retFrame hcode hseed).ρ p = ctx.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) p) := by
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq,
        Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
  rw [Tile.Construction.Intake.ReceiverCube.context_centre_at,
    ← Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length) rfl]
  rfl

theorem ctxC (ctx : ReceiverContext code) :
    ctx.C = Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
  simp only [ReceiverContext.C, Tile.Construction.Intake.ReceiverCube.receiverC_eq]

theorem ctxM (ctx : ReceiverContext code) :
    ctx.M = Tile.Construction.Model.PayloadScale.r5M code.tiles.length := by
  simp only [ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverM_eq]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Return.RetEntryCover



end

-- source: Tile.Construction.Return.CdEntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Construction.Probe.EntryCover Tile.Construction.Return.RetEntryCover

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The C′/D′ frame is the receiver lane translated by `retBase + cdOff`. -/
theorem cdPlace_lane (ctx : ReceiverContext code) (p : Position 3) :
    ctx.cdPlace hcode hseed p = ctx.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff ctx.cdWidth) p)) := by
  unfold ReceiverContext.cdPlace
  exact retFrame_place ctx _

theorem cdWidth_int (ctx : ReceiverContext code) :
    (ctx.cdWidth : ℤ) = (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) -
      (Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℤ) := by
  have hle := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  simp only [ReceiverContext.cdWidth, ctxC ctx, ctxM ctx]
  omega

/-- **Static C′/D′ writer classification.** -/
theorem cd_point (ctx : ReceiverContext code) (point : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hpoint : point ∈ Tile.Construction.Return.CdNativeJ.blockersL ctx.cdWidth) :
    ∃ R : ReceiverRole hcode hseed ctx, receiverWriter .cd R ∧
      rPhase R < 2 * ctx.height + 6 ∧
      R.move.1 = ctx.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P point) := by
  have hk := cdWidth_int ctx
  have hC := ctxC ctx
  have hM := ctxM ctx
  unfold Tile.Construction.Return.CdNativeJ.blockersL at hpoint
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hpoint
  rcases hpoint with rfl | rfl | ⟨j, hj, rfl⟩
  · -- KONN: the last RET move
    have hlast := Tile.Construction.Probe.ReceiverEntryParentGeometry.retMoves_last_position
      (hcode := hcode) (hseed := hseed) ctx
    cases hl : (ctx.retMoves hcode hseed).getLast? with
    | none => rw [hl] at hlast; cases hlast
    | some m =>
      rw [hl, Option.map_some, Option.some.injEq] at hlast
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_of_getLast? hl)
      refine ⟨.ret i, trivial, by simp only [rPhase]; omega, ?_⟩
      show ((ctx.retMoves hcode hseed).get i).1 = _
      rw [hi, hlast]
      rfl
  · -- the writer head: the CHAIN cell `(-1,20,-1)`
    obtain ⟨m, hm, hm1⟩ := Tile.Construction.Return.WriterHead.head_cell_mem_walk ctx.C ctx.M
    obtain ⟨i, hi⟩ := chain_role_of_walk ctx _ (List.mem_map.mpr ⟨m, hm, hm1⟩)
    refine ⟨.chain i, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hi.trans ?_
    rw [cdPlace_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Return.CdNativeJ.cC,
        Tile.Construction.Return.CdNativeJ.sh, Position.translate_apply, pos, hk] <;> omega
  · -- the writer resets: the CHAIN M27 exit guards
    have hjC : j ≤ ctx.C := by
      have hle := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
      have : (j : ℤ) < ctx.cdWidth := by exact_mod_cast hj
      have hC' : (ctx.C : ℤ) = Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
          rw [hC]
      omega
    obtain ⟨i, -, hi⟩ := Tile.Construction.Select.ExitCapGeometry.middle_component ctx j hjC
    refine ⟨.chain i, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hi.trans ?_
    rw [cdPlace_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Return.CdNativeJ.sC,
        Tile.Construction.Return.CdNativeJ.sh, Position.translate_apply, pos, hk] <;> omega

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every C′/D′ need of an actual C′/D′ registration has an actual source recipe**, with the
unchanged need index. -/
theorem cd_entry_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.cdMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.cd index))
    (i : Fin (needs hcode hseed (.receiver ctx .cd)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .cd)
      ((needs hcode hseed (.receiver ctx .cd)).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx .cd)) i
  generalize (needs hcode hseed (.receiver ctx .cd)).get i = need at member ⊢
  have listed : need ∈ (Tile.Construction.Return.CdNativeJ.blockersL ctx.cdWidth).map
      (fun point => (⟨.cut, ctx.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P
                      point)⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp listed
  obtain ⟨R, hallowed, hphase, hsite⟩ := cd_point (hcode := hcode) (hseed := hseed) ctx point hpoint
  exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ R hallowed
    (Or.inl (by simp only [rPhase] at hphase ⊢; omega)) hsite

end

end Tile.Construction.Return.CdEntryCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.CdEntryCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase) in
open Tile.Checker.TreeStock (pos) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.cdMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.cd index))
    (i : Fin (needs hcode hseed (.receiver ctx .cd)).length),
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .cd)
      ((needs hcode hseed (.receiver ctx .cd)).get i)) :=
  @Tile.Construction.Return.CdEntryCover.cd_entry_cover_proof
end
