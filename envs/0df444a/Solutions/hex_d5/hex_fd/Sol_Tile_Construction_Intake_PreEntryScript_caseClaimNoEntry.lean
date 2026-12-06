-- Prove2me | solution 1 for Tile.Construction.Intake.PreEntryScript.caseClaimNoEntry
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:44:13.933481+00:00
-- url     : https://prove2.me/submissions/064b71e5-6677-45a6-a2d6-ca7679b3d64a

import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Theorems.hex_ac.hex_dc.Thm_Tile_Construction_Intake_PreEntryScript_preEntryScript
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_ad.hex_39.Thm_Tile_Construction_Intake_OwnIntakeCd_ownIntakeClear
import Theorems.hex_58.hex_e3.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_registrationEnvelope_of_roots
import Theorems.hex_2e.hex_2c.Thm_Tile_Construction_Progress_LosingIntake_losingIntakeClear
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Theorems.hex_7c.hex_98.Thm_Tile_Construction_Seed_Interior_seed_vacant_of_deep
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Construction.Progress.FirstMissing
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FirstMissing

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The first-missing rule needs parents only at entries not already present
exactly: the first missing entry is the only one whose parent is consumed. -/
theorem first_missing_canAttach_of_absent (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length,
      X.1 (script.get i).1 ≠ some (script.get i).2 → ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i hmiss
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

theorem parentAt_of_scriptParent (S : System d Label) (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length)
    (h : ScriptParent S script i) : ParentAt S X script i := by
  obtain ⟨e,j,hj,hpos,hbond⟩ := h
  exact ⟨e,(script.get j).2,hbond,Or.inl ⟨j,hj,hpos,rfl⟩⟩

end Tile.Construction.Progress.FirstMissing



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem claimEntry_cell : claimEntry.cell = (49, 39, 0) := templates_rule.2.2.2.2.2.2.2.2.1

theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem sepA_sound (m : ℕ) {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepA bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (aAnchor m a) p ≠ addCell (aAnchor m b) q := by
  intro heq
  simp only [addCell, aAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem sepB_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepB bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (bAnchor a) p ≠ addCell (bAnchor b) q := by
  intro heq
  simp only [addCell, bAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hx' : p.1 = q.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.2.1 - q.2.1 = 17 * (b - a) := by omega
  have hmod : (p.2.1 - q.2.1) % 17 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.2.1 - q.2.1) / 17 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hx', hz', hmod, hdiv, hbad] at hh

theorem neA {m : ℕ} {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepA bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InA m T1 O1 c) (hd : InA m T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepA_sound m h hx hy (hO a b ha hb)

theorem neB {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepB bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InB T1 O1 c) (hd : InB T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepB_sound h hx hy (hO a b ha hb)

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem nodup_famA (m : ℕ) {T : List Cell} (hT : T.Nodup)
    (hsep : sepA (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famA m T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famA, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famA m hT hsep k, ?_⟩
      intro c hc d hd
      exact neA hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inA_single hc) (inA_fam hd)

theorem nodup_famB {T : List Cell} (hT : T.Nodup)
    (hsep : sepB (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famB T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famB, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famB hT hsep k, ?_⟩
      intro c hc d hd
      exact neB hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_single hc) (inB_fam hd)

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells

theorem claimCell_eqR : claimCell = claimCellR := claimEntry_cell

theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

theorem chk_nodup :
    hCells.Nodup ∧ aPCells.Nodup ∧ astopCells.Nodup ∧ binCells.Nodup ∧ bPCells.Nodup ∧
      bstopCells.Nodup := by
  have h : hCellsR.Nodup ∧ aPCellsR.Nodup ∧ astopCellsR.Nodup ∧ binCellsR.Nodup ∧
      bPCellsR.Nodup ∧ bstopCellsR.Nodup := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The route-A pair checks (`true`: every offset; otherwise the offsets that
occur). -/
theorem chk_sepA :
    sepA (fun _ => true) [claimCell] [saNext] = true ∧
    sepA (fun _ => true) [claimCell] [caCell] = true ∧
    sepA (fun _ => true) [claimCell] hCells = true ∧
    sepA (fun _ => true) [claimCell] aPCells = true ∧
    sepA (fun _ => true) [claimCell] astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) [saNext] [saNext] = true ∧
    sepA (fun _ => true) [saNext] [caCell] = true ∧
    sepA (fun _ => true) [saNext] hCells = true ∧
    sepA (fun _ => true) [saNext] aPCells = true ∧
    sepA (fun d => decide (d ≤ 0)) [saNext] astopCells = true ∧
    sepA (fun _ => true) [caCell] hCells = true ∧
    sepA (fun d => decide (0 ≤ d)) [caCell] aPCells = true ∧
    sepA (fun _ => true) [caCell] astopCells = true ∧
    sepA (fun d => decide (d < 0)) hCells aPCells = true ∧
    sepA (fun _ => true) hCells astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) aPCells aPCells = true ∧
    sepA (fun _ => true) aPCells astopCells = true := by
  have h : sepA (fun _ => true) [claimCellR] [saNext] = true ∧
      sepA (fun _ => true) [claimCellR] [caCell] = true ∧
      sepA (fun _ => true) [claimCellR] hCellsR = true ∧
      sepA (fun _ => true) [claimCellR] aPCellsR = true ∧
      sepA (fun _ => true) [claimCellR] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) [saNext] [saNext] = true ∧
      sepA (fun _ => true) [saNext] [caCell] = true ∧
      sepA (fun _ => true) [saNext] hCellsR = true ∧
      sepA (fun _ => true) [saNext] aPCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≤ 0)) [saNext] astopCellsR = true ∧
      sepA (fun _ => true) [caCell] hCellsR = true ∧
      sepA (fun d => Decidable.decide (0 ≤ d)) [caCell] aPCellsR = true ∧
      sepA (fun _ => true) [caCell] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d < 0)) hCellsR aPCellsR = true ∧
      sepA (fun _ => true) hCellsR astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) aPCellsR aPCellsR = true ∧
      sepA (fun _ => true) aPCellsR astopCellsR = true := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, claimCell_eqR]
  exact h

/-- The route-B pair checks. -/
theorem chk_sepB :
    sepB (fun d => decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
    sepB (fun _ => true) [sbNext] [cbCell] = true ∧
    sepB (fun _ => true) [sbNext] binCells = true ∧
    sepB (fun _ => true) [sbNext] bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) [sbNext] bstopCells = true ∧
    sepB (fun _ => true) [sbNext] [cprimeIn.cell] = true ∧
    sepB (fun _ => true) [cbCell] binCells = true ∧
    sepB (fun d => decide (0 ≤ d)) [cbCell] bPCells = true ∧
    sepB (fun _ => true) [cbCell] bstopCells = true ∧
    sepB (fun _ => true) [cbCell] [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d < 0)) binCells bPCells = true ∧
    sepB (fun _ => true) binCells bstopCells = true ∧
    sepB (fun _ => true) binCells [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d ≠ 0)) bPCells bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) bPCells bstopCells = true ∧
    sepB (fun _ => true) bPCells [cprimeIn.cell] = true ∧
    sepB (fun _ => true) bstopCells [cprimeIn.cell] = true := by
  have h : sepB (fun d => Decidable.decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
      sepB (fun _ => true) [sbNext] [cbCell] = true ∧
      sepB (fun _ => true) [sbNext] binCellsR = true ∧
      sepB (fun _ => true) [sbNext] bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) [sbNext] bstopCellsR = true ∧
      sepB (fun _ => true) [sbNext] [cprimeCellR] = true ∧
      sepB (fun _ => true) [cbCell] binCellsR = true ∧
      sepB (fun d => Decidable.decide (0 ≤ d)) [cbCell] bPCellsR = true ∧
      sepB (fun _ => true) [cbCell] bstopCellsR = true ∧
      sepB (fun _ => true) [cbCell] [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d < 0)) binCellsR bPCellsR = true ∧
      sepB (fun _ => true) binCellsR bstopCellsR = true ∧
      sepB (fun _ => true) binCellsR [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d ≠ 0)) bPCellsR bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) bPCellsR bstopCellsR = true ∧
      sepB (fun _ => true) bPCellsR [cprimeCellR] = true ∧
      sepB (fun _ => true) bstopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The band checks: every route-A template cell except ASTOP has `y ≥ 8`;
route-B templates stay at `y ≤ 5` (periods: `y ≤ 21`, one pitch lower). -/
theorem chk_band :
    ([claimCell, saNext, caCell] ++ hCells ++ aPCells).all
      (fun c => decide (8 ≤ c.2.1)) = true ∧
    ([sbNext] ++ bPCells).all (fun c => decide (c.2.1 ≤ 21)) = true ∧
    ([cbCell, cprimeIn.cell] ++ binCells ++ bstopCells).all (fun c => decide (c.2.1 ≤ 5)) =
        true := by
  have h : ([claimCellR, saNext, caCell] ++ hCellsR ++ aPCellsR).all
        (fun c => Decidable.decide (8 ≤ c.2.1)) = true ∧
      ([sbNext] ++ bPCellsR).all (fun c => Decidable.decide (c.2.1 ≤ 21)) = true ∧
      ([cbCell, cprimeCellR] ++ binCellsR ++ bstopCellsR).all
        (fun c => Decidable.decide (c.2.1 ≤ 5)) = true := by
    decide +kernel
  rw [cprimeIn_cellR, hCells_eq, aPCells_eq, binCells_eq, bPCells_eq, bstopCells_eq,
    claimCell_eqR]
  exact h

/-- ASTOP (at `a_0 = b_m`) against every route-B template: only the B periods at
the lower anchors `b_g`, `g < m`, can share a column with it, and they do not. -/
theorem chk_sepAstop :
    sepB (fun _ => true) astopCells [sbNext] = true ∧
    sepB (fun _ => true) astopCells [cbCell] = true ∧
    sepB (fun _ => true) astopCells binCells = true ∧
    sepB (fun d => decide (d < 0)) astopCells bPCells = true ∧
    sepB (fun _ => true) astopCells bstopCells = true ∧
    sepB (fun _ => true) astopCells [cprimeIn.cell] = true := by
  have h : sepB (fun _ => true) astopCellsR [sbNext] = true ∧
      sepB (fun _ => true) astopCellsR [cbCell] = true ∧
      sepB (fun _ => true) astopCellsR binCellsR = true ∧
      sepB (fun d => Decidable.decide (d < 0)) astopCellsR bPCellsR = true ∧
      sepB (fun _ => true) astopCellsR bstopCellsR = true ∧
      sepB (fun _ => true) astopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem mem_blockersA {n m : ℕ} {c : Cell} (h : c ∈ blockersA n m) :
    InA m [claimCell] (· = n) c ∨ InA m [saNext] (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m [caCell] (· = 0) c := by
  simp only [blockersA, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨(n : ℤ), rfl, claimCell, List.mem_singleton_self _, h⟩
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩)

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

theorem mem_blockersB {m : ℕ} {c : Cell} (h : c ∈ blockersB m) :
    InB [sbNext] (fun a => 0 ≤ a ∧ a < m) c ∨ InB [cbCell] (· = 0) c := by
  simp only [blockersB, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (inB_fam h)
  · exact Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))

theorem bandA {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell}
    (hT : ∀ x ∈ T, 8 ≤ x.2.1) (hc : InA m T O c) : 17 * (m : ℤ) + 8 ≤ c.2.1 := by
  obtain ⟨a, -, x, hx, rfl⟩ := hc
  have := hT x hx
  simp only [addCell, aAnchor]
  omega

theorem bandB {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell} (Y : ℤ)
    (hT : ∀ x ∈ T, x.2.1 ≤ Y) (hO : ∀ a, O a → 17 * a + Y ≤ 17 * (m : ℤ) + 5)
    (hc : InB T O c) : c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  have h1 := hT x hx
  have h2 := hO a ha
  simp only [addCell, bAnchor]
  omega

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Every route-A cell (walk or blocker) other than an ASTOP cell lies at
`y ≥ 17 m + 8`. -/
theorem band_groupA {n m : ℕ} {c : Cell}
    (h : c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) :
    17 * (m : ℤ) + 8 ≤ c.2.1 := by
  have hb := band_all chk_band.1
  rcases h with h | h | h
  · rcases mem_blockersA h with h | h | h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h

/-- Every route-B cell (walk, C' entry or blocker) lies at `y ≤ 17 m + 5`. -/
theorem band_groupB {m : ℕ} {c : Cell} (h : c ∈ blockersB m ∨ c ∈ cellsWB m) :
    c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  have h21 := band_all chk_band.2.1
  have h5 := band_all chk_band.2.2
  rcases h with h | h
  · rcases mem_blockersB h with h | h
    · exact bandB 21 (fun x hx => h21 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
  · rcases mem_cellsWB h with h | h | h | h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 21 (fun x hx => h21 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx])) (fun a ha => by omega) h

/-- ASTOP, at the anchor `a_0 = b_m`, avoids every route-B cell (`chk_sepAstop`). -/
theorem astop_ne {m : ℕ} {c d : Cell} (hc : InA m astopCells (· = 0) c)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_sepAstop
  have hc' : InB astopCells (· = (m : ℤ)) c := by
    obtain ⟨a, rfl, x, hx, rfl⟩ := hc
    exact ⟨m, rfl, x, hx, by rw [bAnchor_eq_aAnchor]⟩
  rcases hd with hd | hd
  · rcases mem_blockersB hd with hd | hd
    · exact neB h1 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h2 (fun _ _ _ _ => rfl) hc' hd
  · rcases mem_cellsWB hd with hd | hd | hd | hd
    · exact neB h3 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h4 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc' hd
    · exact neB h5 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h6 (fun _ _ _ _ => rfl) hc' hd

theorem cross_ne {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m ∨ c ∈ cellsWA n m)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  have hc' : (c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨
      InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) ∨ InA m astopCells (· = 0) c := by
    rcases hc with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases mem_cellsWA hc with h | h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  rcases hc' with hc' | hc'
  · intro heq
    have h1 := band_groupA hc'
    have h2 := band_groupB hd
    rw [heq] at h1
    omega
  · exact astop_ne hc' hd

theorem sepAA {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m) (hd : d ∈ cellsWA n m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepA
  rcases mem_blockersA hc with hc | hc | hc <;> rcases mem_cellsWA hd with hd | hd | hd
  · exact neA h3 (fun _ _ _ _ => rfl) hc hd
  · exact neA h4 (fun _ _ _ _ => rfl) hc hd
  · exact neA h5 (fun _ _ _ _ => rfl) hc hd
  · exact neA h8 (fun _ _ _ _ => rfl) hc hd
  · exact neA h9 (fun _ _ _ _ => rfl) hc hd
  · exact neA h10 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h11 (fun _ _ _ _ => rfl) hc hd
  · exact neA h12 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h13 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersA (n m : ℕ) : (blockersA n m).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := chk_sepA
  rw [blockersA, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_famA m (List.nodup_singleton _) h6 n, List.nodup_singleton _, ?_⟩⟩
  · intro hmem
    rw [List.mem_append] at hmem
    have hc : InA m [claimCell] (· = n) (addCell (aAnchor m n) claimEntry.cell) :=
      ⟨n, rfl, claimCell, List.mem_singleton_self _, rfl⟩
    rcases hmem with h | h
    · exact neA h1 (fun _ _ _ _ => rfl) hc (inA_fam h) rfl
    · rw [List.mem_singleton] at h
      exact neA h2 (fun _ _ _ _ => rfl) hc ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩ rfl
  · intro c hc d hd
    rw [List.mem_singleton] at hd
    exact neA h7 (fun _ _ _ _ => rfl) (inA_fam hc) ⟨0, rfl, caCell, List.mem_singleton_self _, hd⟩

theorem nodup_cellsWA (n m : ℕ) : (cellsWA n m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, h16, h17⟩ := chk_sepA
  obtain ⟨nH, nP, nS, -⟩ := chk_nodup
  rw [cellsWA, List.nodup_append, List.nodup_append]
  refine ⟨⟨nH.map (addCell_injective _), nodup_famA m nP h16 n, ?_⟩,
    nS.map (addCell_injective _), ?_⟩
  · intro c hc d hd
    exact neA h14 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inA_single hc) (inA_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neA h15 (fun _ _ _ _ => rfl) (inA_single hc) (inA_single hd)
    · exact neA h17 (fun _ _ _ _ => rfl) (inA_fam hc) (inA_single hd)

theorem sepBB {m : ℕ} {c d : Cell} (hc : c ∈ blockersB m) (hd : d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chk_sepB
  rcases mem_blockersB hc with hc | hc <;> rcases mem_cellsWB hd with hd | hd | hd | hd
  · exact neB h3 (fun _ _ _ _ => rfl) hc hd
  · exact neB h4 (fun _ _ _ _ => rfl) hc hd
  · exact neB h5 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h6 (fun _ _ _ _ => rfl) hc hd
  · exact neB h7 (fun _ _ _ _ => rfl) hc hd
  · exact neB h8 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h9 (fun _ _ _ _ => rfl) hc hd
  · exact neB h10 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersB (m : ℕ) : (blockersB m).Nodup := by
  obtain ⟨h1, h2, -⟩ := chk_sepB
  rw [blockersB, List.nodup_append]
  refine ⟨nodup_famB (List.nodup_singleton _) h1 m, List.nodup_singleton _, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton] at hd
  exact neB h2 (fun _ _ _ _ => rfl) (inB_fam hc)
    (inB_zero (by rw [hd]; exact List.mem_singleton_self _))

theorem nodup_cellsWB (m : ℕ) : (cellsWB m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepB
  obtain ⟨-, -, -, nB, nP, nS⟩ := chk_nodup
  rw [cellsWB, List.nodup_append, List.nodup_append, List.nodup_append]
  have hX : ∀ {c}, c ∈ [cprimeIn.cell] → InB [cprimeIn.cell] (· = 0) c := fun h => inB_zero h
  refine ⟨⟨⟨nB.map (addCell_injective _), nodup_famB nP h14 m, ?_⟩, nS, ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro c hc d hd
    exact neB h11 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inB_single hc) (inB_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neB h12 (fun _ _ _ _ => rfl) (inB_single hc) (inB_zero hd)
    · exact neB h15 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_fam hc) (inB_zero hd)
  · intro c hc d hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact neB h13 (fun _ _ _ _ => rfl) (inB_single hc) (hX hd)
    · exact neB h16 (fun _ _ _ _ => rfl) (inB_fam hc) (hX hd)
    · exact neB h17 (fun _ _ _ _ => rfl) (inB_zero hc) (hX hd)

/-- **The blockers and the cells of the walk (with the C' entry) are pairwise
distinct.** -/
theorem nodup_all (n m : ℕ) :
    (blockers n m ++ (walk n m ++ [cprimeIn]).map Entry.cell).Nodup := by
  rw [walk_cells, blockers, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_blockersA n m, nodup_blockersB m, ?_⟩,
    ⟨nodup_cellsWA n m, nodup_cellsWB m, ?_⟩, ?_⟩
  · intro c hc d hd
    exact cross_ne (Or.inl hc) (Or.inl hd)
  · intro c hc d hd
    exact cross_ne (Or.inr hc) (Or.inr hd)
  · intro c hc d hd
    rw [List.mem_append] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sepAA hc hd
    · exact cross_ne (Or.inl hc) (Or.inr hd)
    · exact (cross_ne (Or.inr hd) (Or.inl hc)).symm
    · exact sepBB hc hd

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Return.TemplateTurns
section

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT astopT binFork bcontT bstopT)

open Tile.Geometry.Segments (Pt polyline)

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1

theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1

theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1

theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1

theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1

theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1

theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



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

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Progress.DemandSupport
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DemandSupport

open Tile.ATAM Tile.Geometry Tile.Blocks

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}

/-- **Demand reduction** (M4 §1, line 72). At temperature one a raw demand at
`y` has `y` undecoded and a face neighbour decoded to `u` with a positive bond
between the demanded `t` and `u` on that face. -/
theorem demand_support
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL) (hone : T.temperature = 1)
    {X : RawAssembly 3 (GluePort SL)} {y : Position 2} {t : TileType 2 (GluePort TL)}
    (h : Tile.Construction.Model.Witness.RawDemand R slice T X y t) :
    t ∈ T.tileSet ∧ R.represented slice X y = none ∧
      ∃ (e : Direction 2) (u : TileType 2 (GluePort TL)),
        R.represented slice X (Position.translate e.step y) = some u ∧
          0 < bondStrength T.glue.interactionLaw t u e := by
  obtain ⟨ht,hen⟩ := h
  rw [hone] at hen
  obtain ⟨hvac,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  refine ⟨ht,hvac,e,?_⟩
  unfold SupportingSide contribution at hside
  rcases hx : R.represented slice X (Position.translate e.step y) with _ | u
  · rw [hx] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  · rw [hx] at hside
    exact ⟨u,rfl,hside⟩

end Tile.Construction.Progress.DemandSupport



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n e.2 q)) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ h

variable {SL : Type} [DecidableEq SL]

section Cube

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_blockIndex inCube_rotSide_of_bounds)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

/-- A lane-box cell is placed inside the destination cube. -/
theorem box_inCube {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (s : Side) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi; have := hb.z_lo; have := hb.z_hi
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **`recv_home`**: a lane-box cell lies in the destination's block. -/
theorem deep_home {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  laneCell_blockIndex n e (box_inCube hb e.2)

/-- **Depth of a deep lane cell**: at least `123` from every face. -/
theorem deep_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (s : Side) (f : Fin 4) : 123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi
  have := hb.y_hi
  rw [hH]
  unfold lanePt
  fin_cases s <;> fin_cases f <;> simp only [depthOf, rotSide, gX, gY] <;> omega

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

section Ret

open Tile.Construction.Return.WinnerReturnForced

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- A cell of a polyline lies in a box once the turning points do
(`Tile.Construction.Chain.TemplateBoxes.polyline_inReg`). -/
theorem inBox_of_poly {xl xh yl yh zl zh : ℤ} {xs : List Segments.Pt}
    (h : ∀ c ∈ xs, Segments.InReg xl xh yl yh zl zh c) {c : Cell}
    (hc : c ∈ Segments.polyline xs) :
    decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh) = true :=
  decide_eq_true (Tile.Construction.Chain.TemplateBoxes.polyline_inReg h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [hCells, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.startT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.startTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [aPCells, aPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.acontT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.acontTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [astopCells, Tile.Construction.Return.TemplateTurns.astopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.astopTurns, Segments.InReg])
      hc

theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [binCells, Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.binForkTurns,
      Segments.InReg]) hc

theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bPCells, bPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.bcontT_poly,
    Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.bcontTurns,
          Tile.Construction.Return.TemplateTurns.binForkTurns, Segments.InReg]) hc

theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bstopCells, Tile.Construction.Return.TemplateTurns.bstopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.bstopTurns, Segments.InReg])
      hc

theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12
    [Tile.Construction.Return.Generated.cprimeIn.cell] =
    true := by
  simp [boxB, Tile.Construction.Return.Generated.cprimeIn,
      Tile.Construction.Return.Generated.Entry.cell]

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P P_injective GoodStep GoodRoute walk blk)

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -3 ≤ c.1 ∧ c.1 ≤ -1 ∧ c.2.2 ≤ 0) ∧
    konnC ∉ headC ∧ cC ∉ headC ∧ sC ∉ headC ∧ (∀ c ∈ headC, c ∉ perC) ∧
    (∀ c ∈ headC, c ∉ tailC) := by
  decide

theorem per_geom : perC.Nodup ∧ ∀ c ∈ perC, -33 ≤ c.1 ∧ c.1 ≤ -1 ∧ 3 ≤ c.2.1 ∧ c.2.2 ≤ 0 ∧
    (c.1 = -33 → c.2.2 = 0) ∧ (c.1 = -1 → c.2.2 = -1) := by
  decide

theorem tail_geom : tailC.Nodup ∧ ∀ c ∈ tailC, c.1 = -1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 2 ∧ c.2.2 = 0 := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh {c c' : Pt} {k k' : ℕ} (h : c + sh k = c' + sh k') :
    c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h
  exact ⟨by omega, h.2.1, h.2.2⟩

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

/-- Two period cells at anchors `k > j` never meet. -/
theorem per_sep {c c' : Pt} (hc : c ∈ perC) (hc' : c' ∈ perC) {j k : ℕ} (hjk : j < k) :
    c + sh k ≠ c' + sh j := by
  intro h
  obtain ⟨e1, -, e3⟩ := eq_add_sh h
  obtain ⟨b1, b2, -, -, b5, -⟩ := per_geom.2 c hc
  obtain ⟨b1', b2', -, -, -, b6'⟩ := per_geom.2 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have f1 := b5 (by omega)
  have f2 := b6' (by omega)
  omega

/-- A head cell at anchor `k` never meets a period cell at anchor `j ≤ k`. -/
theorem head_per_sep {h c : Pt} (hh : h ∈ headC) (hc : c ∈ perC) {j k : ℕ} (hjk : j ≤ k) :
    h + sh k ≠ c + sh j := by
  intro he
  rcases Nat.lt_or_ge j k with hjk' | hjk'
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨b1, b2, -⟩ := per_geom.2 c hc
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk'
    omega
  · have hjk2 : j = k := le_antisymm hjk hjk'
    subst hjk2
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.1 h hh hc

/-- A head cell never meets a tail cell. -/
theorem head_tail_sep {h t : Pt} (hh : h ∈ headC) (ht : t ∈ tailC) (k : ℕ) :
    h + sh k ≠ t + sh 0 := by
  intro he
  by_cases hk : k = 0
  · subst hk
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.2 h hh ht
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨t1, -⟩ := tail_geom.2 t ht
    have : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    push_cast at e1
    omega

/-- A period cell never meets a tail cell. -/
theorem per_tail_sep {c t : Pt} (hc : c ∈ perC) (ht : t ∈ tailC) (j : ℕ) :
    c + sh j ≠ t + sh 0 := by
  intro he
  obtain ⟨-, e2, -⟩ := eq_add_sh he
  obtain ⟨-, -, b3, -⟩ := per_geom.2 c hc
  obtain ⟨-, -, t3, -⟩ := tail_geom.2 t ht
  omega

theorem persC_nodup : ∀ k, (persC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [persC]
    refine (nodup_shift _ _ per_geom.1).append (persC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_persC hb
    exact per_sep hc hc' (Nat.lt_succ_of_le hj) he

/-- **The route visits distinct cells** (the gate included), for every `k`. -/
theorem cellsK_nodup (k : ℕ) : (cellsK k).Nodup := by
  have hH := nodup_shift _ (sh k) head_geom.1
  have hT := nodup_shift _ (sh 0) tail_geom.1
  have hPT : (persC k ++ tailC.map (· + sh 0)).Nodup := by
    refine (persC_nodup k).append hT ?_
    intro a ha hb
    obtain ⟨j, -, -, c, hc, rfl⟩ := mem_persC ha
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact per_tail_sep hc ht j he.symm
  refine hH.append hPT ?_
  intro a ha hb
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c, hc, he⟩ := mem_persC hb
    exact head_per_sep hh hc hj he
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact head_tail_sep hh ht k he.symm

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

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

theorem cellsK_z (k : ℕ) : ∀ c ∈ cellsK k, c.2.2 ≤ 0 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.2
    obtain ⟨x, y, z⟩ := h
    simpa [sh] using this
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.2.2.1
    obtain ⟨x, y, z⟩ := c0
    simpa [sh] using this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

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

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC head_geom per_geom tail_geom sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The C′/D′ cells of entry station `k` have `x ≤ 32k - 1`. -/
theorem cellsK_x (k : ℕ) : ∀ c ∈ cellsK k, c.1 ≤ 32 * (k : ℤ) - 1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.1
    obtain ⟨x, y, z⟩ := h
    simp [sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, hj, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.1
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).1
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end TailCells

end Tile.Construction.Native.ZoneTable



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Native.ClaimFactsS4
section

open Tile.Construction.Return.CdNativeJ (cellsK)

open Tile.Construction.Return.CdNativeJ (cellsK cdOff headC perC tailC persC sh mem_persC head_geom per_geom tail_geom cdFullJ cdFull_cell)

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.ClaimFactsS4

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot)

open Tile.Construction.Family.FamNativeSelected2

open Tile.Construction.Race (Race55Source.zp)

section Own

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

open Tile.Construction.Labels.CDprime (Port)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode}

/-- The `y`/`z` extent of the fixed C′/D′ pieces (five fixed local pieces; `decide` on them as in
`Tile.Construction.Return.CdNativeJ.head_geom`). -/
theorem head_yz : ∀ c ∈ headC, -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

theorem per_yz : ∀ c ∈ perC, c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`**: `x ∈ [-3, 32k-1]`, `y ∈ [-8, 77]`, `z ∈ [-35, 0]`. -/
theorem cellsK_box (k : ℕ) : ∀ c ∈ cellsK k,
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (k : ℤ) - 1 ∧ -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 ∧ c.2.2 ≤ 0 := by
  intro c hc
  have hx := Tile.Construction.Native.ZoneTable.cellsK_x k c hc
  have hz0 := Tile.Construction.Return.CdNativeJ.cellsK_z k c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have h1 := (head_geom.2.1 h hh)
    have h2 := head_yz h hh
    obtain ⟨x, y, z⟩ := h
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hjk, c0, hc0, rfl⟩ := mem_persC hc
    have h1 := per_geom.2 c0 hc0
    have h2 := per_yz c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have h1 := tail_geom.2 t ht
    obtain ⟨x, y, z⟩ := t
    simp [sh] at h1 hx hz0 ⊢
    omega

end Own

end Tile.Construction.Native.ClaimFactsS4



end

-- source: Tile.Construction.Native.GateFibre4
section

open Tile.Construction.Return.CdNativeJ (gateTile cellsK cdOff headC perC tailC persC mem_persC)

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Native.GateFibre4

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Return.RetNativeJ (rotD refRet retRows)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

section Gate

end Gate

section Apart

open Tile.Construction.Return.WinnerReturnForced (walk cellsWA cellsWB binCells bPCells bstopCells addCell aAnchor bAnchor famB mem_cellsWA inB_single inB_fam inB_zero)

open Tile.Construction.Probe.RegionBounds (boxB_mem box_h box_aP box_astop box_bin box_bP box_bstop)

open Tile.Construction.Return.Generated (cellPos cprimeIn)

/-- **Every RET walk cell has `x ≥ -2` and `-1 ≤ z ≤ 12`** (template boxes of
`Tile.Construction.Probe.RegionBounds`; the C′ entry `(-3, -4, 12)` is not a walk cell). -/
theorem walk_bounds {n m : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk n m) : -2 ≤ en.cell.1 ∧ -1 ≤ en.cell.2.2 ∧ en.cell.2.2 ≤ 12 := by
  have h := Tile.Construction.Return.WinnerReturnForced.walk_cells n m
  have hW : cellsWA n m ++ cellsWB m = (cellsWA n m ++ (binCells.map (addCell (bAnchor m)) ++
      famB bPCells m ++ bstopCells)) ++ [cprimeIn.cell] := by
    simp only [cellsWB, List.append_assoc]
  rw [hW, List.map_append, List.map_cons, List.map_nil] at h
  have h2 := List.append_cancel_right h
  have hc : en.cell ∈ (walk n m).map
      Tile.Construction.Return.Generated.Entry.cell := List.mem_map_of_mem hen
  rw [h2] at hc
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp hc with hc | hc
  · rcases mem_cellsWA hc with ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩
    · have := boxB_mem box_h hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_aP hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_astop hx
      rw [he]; simp only [addCell, aAnchor]; omega
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨a, -, x, hx, he⟩ := inB_single hc
        have := boxB_mem box_bin hx
        rw [he]; simp only [addCell, bAnchor]; omega
      · obtain ⟨a, -, x, hx, he⟩ := inB_fam hc
        have := boxB_mem box_bP hx
        rw [he]; simp only [addCell, bAnchor]; omega
    · obtain ⟨a, -, x, hx, he⟩ := inB_zero hc
      have := boxB_mem box_bstop hx
      rw [he]; simp only [addCell, bAnchor]; omega

/-- The first five C′ cells sit at `z = -2`, `x = -3`; every other head cell has `z ≥ -1`
(fixed local piece). -/
theorem head_low : ∀ c ∈ headC, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = -3) := by decide

/-- Every D′ period cell has `z ≥ -1` (fixed local piece). -/
theorem per_low : ∀ c ∈ perC, -1 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`** have `z ≥ -1`, or `z = -2` at `x = 32k - 3`. -/
theorem cellsK_low (k : ℕ) :
    ∀ c ∈ cellsK k, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = 32 * (k : ℤ) - 3) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := head_low h hh
    obtain ⟨x, y, z⟩ := h
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := per_low c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (Tile.Construction.Return.CdNativeJ.tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

end Apart

section Recv

open Tile.Construction.Return.Generated (inventoryTileAt)

end Recv

end

end Tile.Construction.Native.GateFibre4

end



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Seed.Receiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

include hcode hseed

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

end

end Tile.Construction.Seed.Receiver



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Progress.OwnerDescent
section

set_option autoImplicit false

namespace Tile.Construction.Progress.OwnerDescent

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

section Owner

open Tile.Construction.Passes.Out.OutgoingSource

end Owner

theorem postDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : PostDescent y s) : ReturnOf y s := by
  cases s with
  | receiver context role => exact (hP : False).elim
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact hP
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem postDescent_edge (y : Position 2)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : PostDescent y t) : ReturnOf y t ∨ PostDescent y s := by
  cases hedge with
  | receiver => exact (hP : False).elim
  | receiverSelect => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReset => exact Or.inl hP
  | selectReturn => exact Or.inl hP
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    right
    change after.owner = y at hP
    change before.word.sender = y
    rw [dispatch_owner_root,piece] at hP
    rw [← sender]
    exact hP
  | dispatch before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_successor_owner edge]; exact hP
  | dispatchOutgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_outgoing_owner edge]; exact hP
  | outgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [outgoing_successor_owner edge]; exact hP
  | outgoingReceiver => exact (hP : False).elim

theorem returnOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ReturnOf y s) :
    ∃ role choice, s = .selectReturn role choice ∧ role.word.sender = y := by
  cases s with
  | selectReturn role choice => exact ⟨role,choice,rfl,hs⟩
  | receiver => exact (hs : False).elim
  | selectStation => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State2

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Owner-`y` dispatch material has an earlier owner-`y` SELECT return. -/
theorem dispatch_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence}
        {role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (ancestry.registration child).source = .dispatch role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

/-- Owner-`y` outgoing material has an earlier owner-`y` SELECT return. -/
theorem outgoing_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence}
        {role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (hreg : (ancestry.registration child).source = .outgoing role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

end State2

end

end Tile.Construction.Progress.OwnerDescent



end

-- source: Tile.Construction.Seed.Interior
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Interior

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
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The target seed block is decoded in every producible state. -/
theorem origin_decoded (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hst
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact Tile.Construction.Seed.Receiver.target_seed_origin code hcode hseed

/-- An undecoded block of a producible state is not the seed block. -/
theorem ne_origin_of_undecoded {st : (simulator code hcode hseed).State}
    (hst : (simulator code hcode hseed).Producible st) {y : Position 2}
    (hy : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        st.1 y = none) :
    y ≠ (nativeSeedInput code hseed).origin := by
  rintro rfl
  rw [origin_decoded st hst] at hy
  cases hy

end

end Tile.Construction.Seed.Interior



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

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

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

/-- Every native RET walk cell in the RET lane frame is a lane-box point
(`Tile.Construction.Probe.RegionBounds.retTemplate_bounds`; the box half of
`R5RetCdStars.ret_laneBox`). -/
theorem ret_walk_inBox (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1, c2] <;>
    omega

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- Every C′/D′ cell (with B_GATE) in the RET lane frame is a lane-box point
(`Tile.Construction.Native.ClaimFactsS4.cellsK_box`; the box half of `R5RetCdStars.cd_laneBox`). -/
theorem cd_point_inBox (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢ <;>
    unfold hz at hh <;> omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Progress.ReceiverIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ReceiverIdentity

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

/-- The HEAD site depends only on the receiver block and the side. -/
theorem headPosition_eq {c₁ c₂ : ReceiverContext code} (hr : c₁.receiver = c₂.receiver)
    (hs : c₁.side = c₂.side) : c₁.headPosition = c₂.headPosition := by
  unfold ReceiverContext.headPosition ReceiverContext.place
  rw [hr,hs]

/-- **Context identity.** In a finite actual history, receiver material of two
contexts with the same receiver block and side belongs to the same context. -/
theorem context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {o₁ o₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code} {r₁ : ReceiverRole hcode hseed c₁}
    {r₂ : ReceiverRole hcode hseed c₂}
    (h₁ : (ancestry.registration o₁).source = .receiver c₁ r₁)
    (h₂ : (ancestry.registration o₂).source = .receiver c₂ r₂)
    (hr : c₁.receiver = c₂.receiver) (hs : c₁.side = c₂.side) : c₁ = c₂ := by
  obtain ⟨a,-,⟨col₁,idx₁,ha,-⟩,-,hpa,-⟩ := receiver_head_root ancestry h₁
  obtain ⟨b,-,⟨col₂,idx₂,hb,-⟩,-,hpb,-⟩ := receiver_head_root ancestry h₂
  have hab : a = b := finite_occurrence_eq_of_position
    (hpa.trans ((headPosition_eq hr hs).trans hpb.symm))
  subst hab
  rw [ha] at hb
  simp only [AuthSource.receiver.injEq] at hb
  exact hb.1

end

end Tile.Construction.Progress.ReceiverIdentity



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

end Tile.Construction.Select.Cube



end

end

-- source: Tile.Construction.Progress.CaseHeadNoClaim
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaim

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem embed_eq_of_cube {n : ℕ} {p : Position 3} {a b : Position 2}
    (ha : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed a)
    (hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b) : a = b :=
  embed_injective (ha.symm.trans hb)

end

end Tile.Construction.Progress.CaseHeadNoClaim



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem preEntryRoles_cases {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (h : r ∈ preEntryRoles hcode hseed c) : IsClaim r ∨ IsRetCd r := by
  unfold preEntryRoles at h
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl trivial
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact Or.inr trivial
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact Or.inr trivial

theorem ownRetCd_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : OwnRetCd c s) : OwnClaim c s := by
  obtain ⟨r,hr,rfl⟩ := hP
  cases r with
  | claim => rfl
  | q6 => exact (hr.elim id id).elim
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem ownRetCd_edge (c : ReceiverContext code) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : OwnRetCd c t) : OwnClaim c t ∨ OwnRetCd c s := by
  obtain ⟨r,hr,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    cases edge with
    | claim i tip => exact Or.inl rfl
    | claimRet i first => exact Or.inr ⟨.claim,Or.inr trivial,rfl⟩
    | ret i j next => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | retCd i j last first => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | cd i j next => exact Or.inr ⟨.cd i,Or.inl trivial,rfl⟩
    | q6 => exact (hr.elim id id).elim
    | q6Column => exact (hr.elim id id).elim
    | q6Chain => exact (hr.elim id id).elim
    | chain => exact (hr.elim id id).elim
    | chainProbe => exact (hr.elim id id).elim
    | probe => exact (hr.elim id id).elim
    | probeReset => exact (hr.elim id id).elim
    | reset => exact (hr.elim id id).elim
    | resetProbe => exact (hr.elim id id).elim
    | probeApex => exact (hr.elim id id).elim
    | apex => exact (hr.elim id id).elim
  | outgoingReceiver before context column index =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    exact (hr.elim id id).elim
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

/-- RET/CD/claim material of a context has an actual claim of that same context. -/
theorem retCd_own_claim {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : IsRetCd r ∨ IsClaim r) :
    ∃ q : history.NonseedOccurrence, (ancestry.registration q).source = .receiver c .claim := by
  obtain ⟨q,-,hq⟩ := exists_ancestor (ownRetCd_init c) (ownRetCd_edge c) ancestry o ⟨r,hr,hreg⟩
  exact ⟨q,hq⟩

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

/-- **One claim per receiver** in a finite actual history. -/
theorem claim_context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {q₁ q₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source = .receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source = .receiver c₂ .claim)
    (hr : c₁.receiver = c₂.receiver) : c₁ = c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁ = q₂ := finite_occurrence_eq_of_position
    (p₁.symm.trans ((centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  simp only [AuthSource.receiver.injEq] at h₂
  exact h₂.1

/-- **Case §2.3** from its residuals. -/
theorem caseClaimNoEntry_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed)
    (scriptR : PreEntryScript code hcode hseed) (functional : RetCdFunctional code hcode hseed)
    (own : OwnIntakeClear code hcode hseed) (losing : LosingIntakeClear code hcode hseed)
    (deep : PreEntryDeep code hcode hseed) :
    CaseClaimNoEntry code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand ⟨⟨child,c,hreg,hy⟩,hnosel⟩
  subst hy
  have hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      c.receiver = none :=
    (Tile.Construction.Progress.DemandSupport.demand_support _ _ _
        (by rw [CanonicalTargetCode.system_temperature]; exact h1)
      hdemand).2.1
  obtain ⟨lu,hlu,hstock,hpar⟩ := scriptR st placements run raw ancestry materials child c hreg
      hnosel hund
  obtain ⟨hfun,hfunLu⟩ := functional st placements run raw ancestry materials child c hreg hnosel
      hund
  have hown := own st placements run raw ancestry materials child c hreg hnosel hund
  have hlosing := losing st placements run raw ancestry materials child c hreg hnosel hund
  obtain ⟨hdeep,hdeepLu⟩ := deep st placements run raw ancestry materials child c hreg hnosel hund
  have hnotOrigin : c.receiver ≠ (nativeSeedInput code hseed).origin :=
    ne_origin_of_undecoded (Or.inl (run.toFiniteProduces _)) hund
  have hcubeR : ∀ r : ReceiverRole hcode hseed c,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) r.move.1 =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver :=
    fun r => Tile.Construction.Intake.ReceiverCube.receiverCube c r
  have hcubeLu : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      lu.position =
      Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
    obtain ⟨hw,hs,ho,hf,-⟩ := hlu
    have := selectCube lu ⟨c,hw,hs,ho,hf⟩
    rw [this,hw]
    rfl
  /- A generic occupant at a deep site `p` of `B(c.receiver)` that is a RET/CD
  site or the LU site: it is RET/CD material of `c` at a RET/CD site. -/
  have occupant : ∀ (p : Position 3) (τ : TileType 3 (GluePort String)),
      ((∃ r : ReceiverRole hcode hseed c, IsRetCd r ∧ r.move.1 = p) ∨ p = lu.position) →
      st.1 p = some τ →
      ∃ r : ReceiverRole hcode hseed c, IsRetCd r ∧ r.move.1 = p ∧ r.move.2 = τ := by
    intro p τ hsite hτ
    have hcubeP : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
      rcases hsite with ⟨r,-,rfl⟩ | rfl
      · exact hcubeR r
      · exact hcubeLu
    have hdeepP : Deep code.tiles.length p := by
      rcases hsite with ⟨r,hr,rfl⟩ | rfl
      · exact hdeep r hr
      · exact hdeepLu lu hlu
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · exfalso
      rw [seed_vacant_of_deep hnotOrigin hcubeP hdeepP] at hsp
      cases hsp
    · have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      rw [hpos] at henv
      generalize hs : (ancestry.registration o).source = s at hnode henv
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = p := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hrecv : c'.receiver = c.receiver :=
          embed_eq_of_cube (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c' r') hcubeP
        by_cases hrc : IsRetCd r' ∨ IsClaim r'
        · -- RET/CD/claim material of y is material of c
          obtain ⟨q,hq⟩ := retCd_own_claim ancestry hs hrc
          have hcc := claim_context_unique ancestry hq hreg hrecv
          subst hcc
          rcases hrc with hrd | hcl
          · refine ⟨r',hrd,hmv,?_⟩
            have ht := congrArg Prod.snd hnode
            simp only [AuthSource.move] at ht
            rw [ht,htile]
          · exfalso
            cases r' <;> try exact hcl.elim
            rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hown .claim id).1 r hr (hrp.trans hmv.symm)
            · exact (hown .claim id).2 lu hlu hmv.symm
        · exfalso
          have hint : IsIntake r' := by
            cases r' <;> first | trivial | exact hrc (Or.inl trivial)
          have hncl : ¬IsClaim r' := fun h => hrc (Or.inr h)
          by_cases hside : c'.side = c.side
          · have hcc := context_unique ancestry hs hreg hrecv hside
            subst hcc
            rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hown r' (fun h => hrc (Or.inl h))).1 r hr (hrp.trans hmv.symm)
            · exact (hown r' (fun h => hrc (Or.inl h))).2 lu hlu hmv.symm
          · rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hlosing o c' r' hs hrecv hside hint hncl).1 r hr (hrp.trans hmv.symm)
            · exact (hlosing o c' r' hs hrecv hside hint hncl).2 lu hlu hmv.symm
      | selectStation sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inl ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | selectReturn sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inr ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | dispatch dr =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : dr.owner = c.receiver
          · exact hnosel (dispatch_selectPresent hs ho)
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | outgoing orr =>
        exfalso
        rcases henv with hin | ⟨-,f,-,hdepth⟩
        · by_cases ho : orr.owner = c.receiver
          · exact hnosel (outgoing_selectPresent hs ho)
          · exact ho (embed_eq_of_cube hin hcubeP)
        · have := hdeepP f
          omega
  have hlen : (preEntryScript hcode hseed c lu).length =
      (preEntryRoles hcode hseed c).length + 1 := by
    simp [preEntryScript]
  -- script membership
  have hmemScript : ∀ a ∈ preEntryScript hcode hseed c lu,
      (∃ r ∈ preEntryRoles hcode hseed c, r.move = a) ∨ a = (lu.position,lu.tile) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨r,hr,rfl⟩
    · exact Or.inr (List.mem_singleton.mp h)
  have hclaimPresent : st.1 (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 =
      some (ReceiverRole.claim : ReceiverRole hcode hseed c).move.2 := by
    have hnode := (ancestry.registration child).node_eq
    rw [hreg] at hnode
    simp only [AuthSource.move] at hnode
    rw [hnode]
    exact (SourceHistory.finite placements run).nodeAtFinal child
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1
      (preEntryScript hcode hseed c lu) := by
    intro a ha
    rcases hval : st.1 a.1 with _ | τ
    · exact Or.inl rfl
    · right
      rcases hmemScript a ha with ⟨r,hr,rfl⟩ | rfl
      · rcases preEntryRoles_cases hr with hcl | hrd
        · cases r <;> try exact hcl.elim
          rw [hclaimPresent] at hval
          exact hval.symm
        · obtain ⟨r',hrd',hp,ht⟩ := occupant r.move.1 τ (Or.inl ⟨r,hrd,rfl⟩) hval
          rw [← ht,hfun r r' hrd hrd' hp.symm]
      · exfalso
        obtain ⟨r',hrd',hp,-⟩ := occupant lu.position τ (Or.inr rfl) hval
        exact hfunLu lu hlu r' hrd' hp
  have hmissing : ∃ a ∈ preEntryScript hcode hseed c lu, st.1 a.1 ≠ some a.2 := by
    refine ⟨(lu.position,lu.tile),List.mem_append_right _ (List.mem_singleton_self _),?_⟩
    intro hval
    obtain ⟨r',hrd',hp,-⟩ := occupant lu.position lu.tile (Or.inr rfl) hval
    exact hfunLu lu hlu r' hrd' hp
  have hstock' : ∀ a ∈ preEntryScript hcode hseed c lu, a.2 ∈
      (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  have hparent : ∀ i : Fin (preEntryScript hcode hseed c lu).length,
      st.1 ((preEntryScript hcode hseed c lu).get i).1 ≠
          some ((preEntryScript hcode hseed c lu).get i).2 →
        Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
            (preEntryScript hcode hseed c lu) i := by
    intro i hne
    by_cases hi : i.val = 0
    · exfalso
      apply hne
      have h0 : (preEntryScript hcode hseed c lu).get i =
          (ReceiverRole.claim : ReceiverRole hcode hseed c).move := by
        rw [List.get_eq_getElem]
        simp only [hi]
        rfl
      rw [h0]
      exact hclaimPresent
    · exact Tile.Construction.Progress.FirstMissing.parentAt_of_scriptParent _ _ _ _
        (hpar i (Nat.pos_of_ne_zero hi))
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent
    (simulator code hcode hseed) st (preEntryScript hcode hseed c lu) hstock' hparent hcompat
        hmissing
  refine ⟨a.1,a.2,?_,hcan⟩
  rcases hmemScript a ha with ⟨r,-,rfl⟩ | rfl
  · exact hcubeR r
  · exact hcubeLu

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Progress.PreEntryDeep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.PreEntryDeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Seed.Interior

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A deep lane point (`InLaneBox`, height `≥ 9`) of the context's own incoming
lane is `Deep`. -/
theorem lane_deep_place (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : Tile.Construction.Chain.RegionOwned.InLaneBox code.tiles.length C K q) (hy : 9 ≤ q 1) :
    Deep code.tiles.length (context.place q) := by
  intro f
  unfold ReceiverContext.place
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb]
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [Tile.Construction.Model.ServiceModel.centred_at]
  have := Tile.Construction.Chain.RegionOwned.deep_depth hb hy
      (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver
    context.side).2 f
  omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- Every native RET walk cell in the RET lane frame has chain height `≥ 9`. -/
theorem ret_walk_high (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) 1 := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c1]
  omega

/-- Every C′/D′ cell in the RET lane frame has chain height `≥ 9`. -/
theorem cd_point_high (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) 1 := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
    Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢
  omega

/-- Every RET site is deep. -/
theorem ret_deep (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.ret index)).1 := by
  show Deep _ ((context.retMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (ret_walk_inBox _ en hen) (ret_walk_high _ en hen)

/-- Every CD site is deep. -/
theorem cd_deep (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 := by
  show Deep _ ((context.cdMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (cd_point_inBox _ c hc) (cd_point_high _ c hc)

/-- RET and CD sites are deep. -/
theorem retCd_deep (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hr : IsRetCd r) : Deep code.tiles.length r.move.1 := by
  cases r with
  | ret index => exact ret_deep context index
  | cd index => exact cd_deep context index
  | _ => exact hr.elim

/-- Slot 0 of every even select shape is the launch site `(-1,1,1)`. -/
theorem even_slot_zero (d : Fin 4) (b bp : Bool)
    (h : 0 < ((Tile.Construction.Family.Select.evenData d).slots b bp).length) :
    (((Tile.Construction.Family.Select.evenData d).slots b bp)[0]'h).1 =
        Tile.Checker.TreeStock.pos (-1) 1 1 := by
  fin_cases d <;> cases b <;> cases bp <;> rfl

/-- The LU station (even, column 0, slot 0) sits at local `(-1,1,1)`. -/
theorem lu_localPosition (lu : SelectStationRole) (hodd : lu.odd = false)
    (hcol : lu.column.val = 0) (hslot : lu.slot.val = 0) :
    lu.localPosition = Tile.Checker.TreeStock.pos (-1) 1 1 := by
  obtain ⟨word, side, odd, column, trace, ⟨sv, hsv⟩, frame, frame_eq⟩ := lu
  simp only at hodd hcol hslot
  subst hodd hslot
  unfold SelectStationRole.localPosition SelectStationRole.station
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  simp only [hcol, Nat.sub_zero]
  have hcbp : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := by
    simp [Tile.Construction.Passes.Out.OutgoingSource.cbpData]
  have key : ∀ (D : Tile.Construction.Select.Select.Data), D =
      Tile.Construction.Family.Select.evenData side →
      ∀ (h : 0 < (D.slots trace.row.b trace.row.bp).length),
        ((D.slots trace.row.b trace.row.bp)[0]'h).1 = Tile.Checker.TreeStock.pos (-1) 1 1 := by
    rintro D rfl h
    exact even_slot_zero side _ _ h
  rw [key _ hcbp hsv]
  simp [Position.translate]

/-- The frame turn `2 + s` agrees with the RET frame rotation on `(-1,1,1)`. -/
theorem turn_rotP (s : Fin 4) :
    QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + s).val)
        (Tile.Checker.TreeStock.pos (-1) 1 1) =
      rotP 2 s (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  fin_cases s <;> funext i <;> fin_cases i <;> rfl

/-- The LU site is the C′/D′ frame point `(-1,1,1)`. -/
theorem lu_position (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  obtain ⟨-, -, hodd, hframe, hcol, hslot⟩ := h
  unfold SelectStationRole.position
  rw [hframe, lu_localPosition lu hodd hcol hslot]
  unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
    ReceiverContext.cdPlace
  simp only
  rw [turn_rotP]
  unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
  simp only [Position.translate, add_zero, rotP_add]
  abel

/-- The LU site is deep: it is the lane point `(-1,18,1)`. -/
theorem lu_deep (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) : Deep code.tiles.length lu.position := by
  rw [lu_position context lu h]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hh : (0 : ℤ) ≤ hz code.tiles.length := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg
      code.tiles.length
  have hC0 : (0 : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by positivity
  refine lane_deep_place (C := Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
    (K := Tile.Construction.Model.Scale.heightR5 code.tiles.length) context
        ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    (try unfold hz at hh) <;> omega

end Ret

/-- **`PreEntryDeep`**: every RET/CD site and the LU site of the claimed
context are deep. -/
theorem preEntryDeep : PreEntryDeep code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _
  exact ⟨fun r hr => retCd_deep c r hr, fun lu hlu => lu_deep c lu hlu⟩

end

end Tile.Construction.Progress.PreEntryDeep



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

theorem place_coords (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 := by
  have := place_inj context h
  subst this
  exact ⟨rfl, rfl, rfl⟩

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

/-- A RET site is the lane point of a native RET walk cell. -/
theorem ret_site (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ∃ en ∈ _, ((context.retMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨en, hen, rfl⟩

/-- A CD site is the lane point of a C′/D′ cell. -/
theorem cd_site (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ c ∈ Tile.Construction.Return.CdNativeJ.cellsK (Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
              (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
                (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  show ∃ c ∈ _, ((context.cdMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨c, hc, rfl⟩

/-- The LU site is the lane point `(-1,18,1)`. -/
theorem lu_lane (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.place ![-1, 18, 1] := by
  rw [Tile.Construction.Progress.PreEntryDeep.lu_position context lu h]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Return.RetCdFunctional
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetCdFunctional

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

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

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem cellPos_injective : Function.Injective Tile.Construction.Return.Generated.cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [cellPos_zero, cellPos_zero] at h0
  rw [cellPos_one, cellPos_one] at h1
  rw [cellPos_two, cellPos_two] at h2
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-- RET sites are pairwise distinct. -/
theorem ret_pos_nodup (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.retMoves
  simp only [schedR, mv, List.map_map]
  have hall := nodup_all (context.retWidth) (context.height)
  rw [List.nodup_append] at hall
  have hw : ((walk context.retWidth context.height).map Entry.cell).Nodup := by
    have h := hall.2.1
    rw [List.map_append] at h
    exact (List.nodup_append.mp h).1
  have hinj : Function.Injective fun c : Tile.Construction.Return.Generated.Cell =>
      (context.retFrame hcode hseed).ρ (cellPos c) :=
    (context.retFrame hcode hseed).inj.comp cellPos_injective
  have heq : (walk context.retWidth context.height).map
      (Prod.fst ∘ Tile.Construction.Passes.Choice.mapMoveR (context.retFrame hcode hseed).ρ
        (Tile.Construction.Return.RetResidue.fS 2 context.side) ∘ decodeEntry) =
      ((walk context.retWidth context.height).map Entry.cell).map
        (fun c => (context.retFrame hcode hseed).ρ (cellPos c)) := by
    simp only [List.map_map]
    rfl
  rw [heq]
  exact hw.map hinj

/-- A RET site is no CD site. -/
theorem ret_ne_cd (context : ReceiverContext code)
    (i : Fin (context.retMoves hcode hseed).length) (j : Fin (context.cdMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret i)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd j)).1 := by
  obtain ⟨en, hen, he⟩ := ret_site context i
  obtain ⟨c, hc, hc'⟩ := cd_site context j
  rw [he, hc']
  intro h
  obtain ⟨h0, -, h2⟩ := place_coords context h
  have hw := Tile.Construction.Native.GateFibre4.walk_bounds hen
  have hlow := Tile.Construction.Native.GateFibre4.cellsK_low _ c hc
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos, c0, c2] at h0 h2 hlow
  omega

/-- A RET site is not the LU site. -/
theorem ret_ne_lu (context : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed context lu) (i : Fin (context.retMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret i)).1 ≠
      lu.position := by
  obtain ⟨en, hen, he⟩ := ret_site context i
  rw [he, lu_lane context lu hlu]
  intro h
  obtain ⟨-, -, h2⟩ := place_coords context h
  have hw := Tile.Construction.Native.GateFibre4.walk_bounds hen
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c2] at h2
  omega

end Ret

section Cd

open Tile.Construction.Return.CdNativeJ

theorem cdPlace_injective (context : ReceiverContext code) :
    Function.Injective (context.cdPlace hcode hseed) := by
  intro a b h
  unfold ReceiverContext.cdPlace at h
  have := (context.retFrame hcode hseed).inj h
  simpa [Position.translate] using this

/-- CD sites are pairwise distinct. -/
theorem cd_pos_nodup (context : ReceiverContext code) :
    ((context.cdMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.cdMoves
  have h1 : (cdFullJ (Tile.Construction.Native.BoardS.nativeCd context.side)
      (context.cdPlace hcode hseed)
      context.cdWidth).map Prod.fst =
      routeJ (Tile.Construction.Native.BoardS.nativeCd context.side) (context.cdPlace hcode hseed)
          context.cdWidth ++
        [gateJ (Tile.Construction.Native.BoardS.nativeCd context.side)
            (context.cdPlace hcode hseed)] := by
    simp [cdFullJ, cdSchedJ, List.map_map, Function.comp_def]
  rw [h1, routeJ_cells]
  exact (cellsK_nodup _).map ((cdPlace_injective context).comp
      Tile.Construction.Passes.Out.BtermLiftJ.P_injective)

/-- A CD site is not the LU site. -/
theorem cd_ne_lu (context : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed context lu) (j : Fin (context.cdMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd j)).1 ≠
      lu.position := by
  obtain ⟨c, hc, hc'⟩ := cd_site context j
  rw [hc', lu_lane context lu hlu]
  intro h
  obtain ⟨-, -, h2⟩ := place_coords context h
  have hz := cellsK_z _ c hc
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos] at h2 hz
  omega

end Cd

/-- **`RetCdFunctional`**: RET/CD sites carry one tile each, and none is the LU site. -/
theorem retCdFunctional : RetCdFunctional code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _
  refine ⟨fun r r' hr hr' heq => ?_, fun lu hlu r hr => ?_⟩
  · cases r with
    | ret i =>
      cases r' with
      | ret j =>
        exact congrArg Prod.snd (List.inj_on_of_nodup_map (ret_pos_nodup c)
          (List.get_mem _ i) (List.get_mem _ j) heq)
      | cd j => exact absurd heq (ret_ne_cd c i j)
      | _ => exact hr'.elim
    | cd i =>
      cases r' with
      | ret j => exact absurd heq.symm (ret_ne_cd c j i)
      | cd j =>
        exact congrArg Prod.snd (List.inj_on_of_nodup_map (cd_pos_nodup c)
          (List.get_mem _ i) (List.get_mem _ j) heq)
      | _ => exact hr'.elim
    | _ => exact hr.elim
  · cases r with
    | ret i => exact ret_ne_lu c lu hlu i
    | cd j => exact cd_ne_lu c lu hlu j
    | _ => exact hr.elim

end

end Tile.Construction.Return.RetCdFunctional



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseClaimNoEntry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The claimed receiver case now needs only the unchanged temperature-one premise. -/
theorem caseClaimNoEntry_proof (h1 : code.temperature = 1) :
    Tile.Construction.Progress.FiniteEnvelope.CaseClaimNoEntry code hcode hseed :=
  Tile.Construction.Progress.CaseClaimNoEntry.caseClaimNoEntry_of h1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
      (Tile.Construction.Transport.SenderPrime.rootsCanonical
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    Tile.Construction.Select.Cube.selectCube preEntryScript
        Tile.Construction.Return.RetCdFunctional.retCdFunctional
    Tile.Construction.Intake.OwnIntakeCd.ownIntakeClear
        Tile.Construction.Progress.LosingIntake.losingIntakeClear
    Tile.Construction.Progress.PreEntryDeep.preEntryDeep

end

end Tile.Construction.Intake.PreEntryScript



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.PreEntryScript in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (h1 : code.temperature = 1),
    Tile.Construction.Progress.FiniteEnvelope.CaseClaimNoEntry code hcode hseed :=
  @Tile.Construction.Intake.PreEntryScript.caseClaimNoEntry_proof
end
