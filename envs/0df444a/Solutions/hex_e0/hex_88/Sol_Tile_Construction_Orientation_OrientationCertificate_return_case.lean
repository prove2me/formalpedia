-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.return_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:08:57.781969+00:00
-- url     : https://prove2.me/submissions/bc3ae21c-e3b5-489c-96a6-acf7e0dfe1eb

import Theorems.hex_8d.hex_5e.Thm_Tile_Construction_Prefix_PeriodicReturnContact_star_exit_recv
import Theorems.hex_a8.hex_28.Thm_Tile_Construction_Prefix_PeriodicReturnContact_star_return_recv
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem entrance_step : ∀ i : Fin 34,
    entranceTile ⟨i.val, by omega⟩ (entranceOutDir i) =
      some (.entrance (i.val + 1)) ∧
    entranceTile ⟨i.val + 1, by omega⟩ (entranceNextInDir i) =
      some (.entrance (i.val + 1)) := by
  decide +kernel

theorem middle_step : ∀ i : Fin 34,
    middleTile ⟨i.val, by omega⟩ (middleOutDir i) =
      some (.middle (i.val + 1)) ∧
    middleTile ⟨i.val + 1, by omega⟩ (middleNextInDir i) =
      some (.middle (i.val + 1)) := by
  decide +kernel

theorem terminal_step : ∀ i : Fin 35,
    terminalTile ⟨i.val, by omega⟩ (terminalOutDir i) =
      some (.terminal (i.val + 1)) ∧
    terminalTile ⟨i.val + 1, by omega⟩ (terminalNextInDir i) =
      some (.terminal (i.val + 1)) := by
  decide +kernel

theorem entrance_fork_bond :
    entranceTile ⟨34, by decide⟩ zp = some .forkIn ∧
      forkTile zm = some .forkIn := by
  decide +kernel

theorem fork_continue_bond :
    forkTile ym = some .continuePort ∧
      middleTile ⟨0, by decide⟩ yp = some .continuePort := by
  decide +kernel

theorem fork_stop_bond :
    forkTile xm = some .stopPort ∧
      terminalTile ⟨0, by decide⟩ xp = some .stopPort := by
  decide +kernel

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Return.PeriodicReturnSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Decimal spellings retain the unbounded natural index. -/
theorem lab_injective (phase : String) : Function.Injective (lab phase) := by
  intro m n h
  apply Nat.repr_injective
  apply (String.append_right_inj _).mp
  exact (String.append_left_inj "]").mp h

/-- Fixed-prefix extraction does not reduce the unknown decimal suffix. -/
theorem prefixed_mark (head tail : String) (h : 29 < head.toList.length) :
    (head ++ tail).toList[29]? = head.toList[29]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- A fixed character separates every constructor, including the two seams. -/
theorem spell_mark (p : Port) : (spell p).toList[29]? = some (mark p) := by
  cases p with
  | entrance n =>
      have hs : spell (.entrance n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | middle n =>
      have hs : spell (.middle n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | terminal n =>
      have hs : spell (.terminal n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

/-- Exact production spelling, not an assumed injective abstract encoder. -/
theorem spell_injective : Function.Injective spell := by
  intro p q h
  have hm : mark p = mark q := by
    apply Option.some.inj
    rw [← spell_mark, ← spell_mark, h]
  cases p <;> cases q <;> simp only [mark] at hm
  all_goals first
    | exact absurd hm (by decide)
    | rfl
    | exact congrArg Port.entrance (lab_injective "entrance" h)
    | exact congrArg Port.middle (lab_injective "middle" h)
    | exact congrArg Port.terminal (lab_injective "terminal" h)

/-- Equality of an actual String face reflects the semantic source port. -/
theorem faces_eq_some_iff (r : Role) (e : Direction 3) (p : Port) :
    faces r e = some (spell p) ↔ typedFaces r e = some p := by
  unfold faces facesWith
  cases h : typedFaces r e with
  | none => simp
  | some q => simp only [Option.map_some, Option.some.injEq]
              exact ⟨fun h => spell_injective h, fun h => congrArg spell h⟩

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnEndpoints
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- The actual continuePort endpoint has a unique forward source role. -/
theorem continue_unique (r : Role)
    (h : typedFaces r yp = some .continuePort) :
    r = .middle ⟨0, by decide⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      apply congrArg Role.middle
      apply Fin.ext
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

/-- The actual stopPort endpoint has a unique forward source role. -/
theorem stop_unique (r : Role)
    (h : typedFaces r xp = some .stopPort) :
    r = .terminal ⟨0, by decide⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      apply congrArg Role.terminal
      apply Fin.ext
      simp only [typedFaces, terminalTile] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Every serial entrance query has precisely the next source role. -/
theorem entrance_unique (i : Fin 34) (r : Role)
    (h : typedFaces r (entranceNextInDir i) = some (.entrance (i.val + 1))) :
    r = .entrance ⟨i.val + 1, by omega⟩ := by
  cases r with
  | entrance j =>
      simp only [Role.entrance.injEq, Fin.ext_iff]
      simp only [typedFaces, entranceTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp] <;> omega
  | fork =>
      simp only [typedFaces, forkTile, entranceNextInDir] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile, entranceNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnTerminalSelf
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Terminal-to-terminal index decoding, separated from foreign-role exclusion. -/
theorem terminal_self_unique (i : Fin 35) (j : Fin 36)
    (h : terminalTile j (terminalNextInDir i) = some (.terminal (i.val + 1))) :
    j.val = i.val + 1 := by
  simp only [terminalTile, terminalNextInDir] at h
  split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp] <;> omega

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnMerge
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- The repeated merge label receives forward only at the fork. -/
theorem forkIn_unique (r : Role)
    (h : typedFaces r zm = some .forkIn) : r = .fork := by
  cases r with
  | fork => rfl
  | entrance j =>
      simp only [typedFaces, entranceTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      simp only [typedFaces, terminalTile, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnMiddle
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Every serial middle query has precisely the next source role. -/
theorem middle_unique (i : Fin 34) (r : Role)
    (h : typedFaces r (middleNextInDir i) = some (.middle (i.val + 1))) :
    r = .middle ⟨i.val + 1, by omega⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile, middleNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile, middleNextInDir] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [Role.middle.injEq, Fin.ext_iff]
      simp only [typedFaces, middleTile, middleNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp] <;> omega
  | terminal j =>
      simp only [typedFaces, terminalTile, middleNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnTerminal
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- Every serial terminal query has precisely the next source role. -/
theorem terminal_unique (i : Fin 35) (r : Role)
    (h : typedFaces r (terminalNextInDir i) = some (.terminal (i.val + 1))) :
    r = .terminal ⟨i.val + 1, by omega⟩ := by
  cases r with
  | entrance j =>
      simp only [typedFaces, entranceTile, terminalNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | fork =>
      simp only [typedFaces, forkTile, terminalNextInDir] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | middle j =>
      simp only [typedFaces, middleTile, terminalNextInDir, tile2] at h
      split_ifs at h <;> simp_all [tile2, xm, xp, ym, yp, zm, zp]
  | terminal j =>
      apply congrArg Role.terminal
      apply Fin.ext
      exact terminal_self_unique i j h

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnFibres
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

/-- The physical source stock is a set, so duplicate constructor images need
no extra uniqueness hypothesis. This is not an installed-union assertion. -/
theorem stock_fibre_of_unique (e : Direction 3) (p : Port) (next : Role)
    (hnext : typedFaces next e = some p)
    (hunique : ∀ r, typedFaces r e = some p → r = next) :
    recipe.stock.filter (fun t => t e = some (spell p)) = {faces next} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, he⟩
    obtain ⟨r, rfl⟩ := (mem_stock_iff t).mp ht
    exact congrArg faces (hunique r ((faces_eq_some_iff r e p).mp he))
  · intro ht
    subst t
    exact ⟨(mem_stock_iff _).mpr ⟨next, rfl⟩,
      (faces_eq_some_iff next e p).mpr hnext⟩

theorem entrance_stock_fibre (i : Fin 34) :
    recipe.stock.filter (fun t =>
      t (entranceNextInDir i) = some (spell (.entrance (i.val + 1)))) =
      {faces (.entrance ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (entrance_step i).2 (entrance_unique i)

theorem middle_stock_fibre (i : Fin 34) :
    recipe.stock.filter (fun t =>
      t (middleNextInDir i) = some (spell (.middle (i.val + 1)))) =
      {faces (.middle ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (middle_step i).2 (middle_unique i)

theorem terminal_stock_fibre (i : Fin 35) :
    recipe.stock.filter (fun t =>
      t (terminalNextInDir i) = some (spell (.terminal (i.val + 1)))) =
      {faces (.terminal ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (terminal_step i).2 (terminal_unique i)

theorem fork_stock_fibre :
    recipe.stock.filter (fun t => t zm = some (spell .forkIn)) = {faces .fork} :=
  stock_fibre_of_unique _ _ _ entrance_fork_bond.2 forkIn_unique

theorem continue_stock_fibre :
    recipe.stock.filter (fun t => t yp = some (spell .continuePort)) =
      {faces (.middle ⟨0, by decide⟩)} :=
  stock_fibre_of_unique _ _ _ fork_continue_bond.2 continue_unique

theorem stop_stock_fibre :
    recipe.stock.filter (fun t => t xp = some (spell .stopPort)) =
      {faces (.terminal ⟨0, by decide⟩)} :=
  stock_fibre_of_unique _ _ _ fork_stop_bond.2 stop_unique

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.PeriodicReturnEvenExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.Return

/-- Direct adapter to the production family-fibre API. -/
theorem family_fibre_eq (e : Direction 3) (p : Port) :
    family.fibre e (some (spell p)) =
      recipe.stock.filter (fun t => t e = some (spell p)) := by
  simp only [family, Tile.Construction.Family.Family.fibre, Recipe.family_stock]

theorem family_entrance_fibre (i : Fin 34) :
    family.fibre (entranceNextInDir i) (some (spell (.entrance (i.val + 1)))) =
      {faces (.entrance ⟨i.val + 1, by omega⟩)} := by
  rw [family_fibre_eq]
  exact entrance_stock_fibre i

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem entrance_eq (i : Fin 35) : entranceTile i =
    tile2 (entIn i) (if i.val = 0 then .fromHead else .entrance i.val) (entOut i)
      (if i.val = 34 then .forkIn else .entrance (i.val + 1)) := by
  unfold entranceTile entIn entOut
  split_ifs <;> rfl

theorem middle_eq (i : Fin 35) : middleTile i =
    tile2 (midIn i) (if i.val = 0 then .continuePort else .middle i.val) (midOut i)
      (if i.val = 34 then .forkIn else .middle (i.val + 1)) := by
  unfold middleTile midIn midOut
  split_ifs <;> rfl

theorem terminal_eq (i : Fin 36) : terminalTile i =
    tile2 (termIn i) (if i.val = 0 then .stopPort else .terminal i.val) (termOut i)
      (if i.val = 35 then .toQ0 else .terminal (i.val + 1)) := by
  unfold terminalTile termIn termOut
  split_ifs <;> first | rfl | (exfalso; omega)

theorem tile2_some {a b d : Direction 3} {ga gb q : Port} (h : tile2 a ga b gb d = some q) :
    (d = a ∧ q = ga) ∨ (d = b ∧ q = gb) := by
  unfold tile2 at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem fork_some {d : Direction 3} {q : Port} (h : forkTile d = some q) :
    (d = zm ∧ q = .forkIn) ∨ (d = ym ∧ q = .continuePort) ∨ (d = xm ∧ q = .stopPort) := by
  unfold forkTile at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)

theorem ent_succ (i : Fin 34) :
    (entOut ⟨i.val, by omega⟩).opposite = entranceNextInDir i ∧
      entIn ⟨i.val + 1, by omega⟩ = entranceNextInDir i := by
  revert i
  decide +kernel

theorem mid_succ (i : Fin 34) :
    (midOut ⟨i.val, by omega⟩).opposite = middleNextInDir i ∧
      midIn ⟨i.val + 1, by omega⟩ = middleNextInDir i := by
  revert i
  decide +kernel

theorem term_succ (i : Fin 35) :
    (termOut ⟨i.val, by omega⟩).opposite = terminalNextInDir i ∧
      termIn ⟨i.val + 1, by omega⟩ = terminalNextInDir i := by
  revert i
  decide +kernel

theorem child_of (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String) (d : Direction 3)
    (hx : x = frameRole turn r) (hd : roleIn r = d.opposite) :
    ReturnChild turn x (turnJ turn d).opposite :=
  ⟨r, hx, by rw [hd, turnJ_opp]⟩

/-- The output of a serial cell at the fork merge. -/
theorem fork_child (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String)
    (hface : typedFaces r zp = some .forkIn) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn zp).opposite = some (Tile.Construction.Frames.Frozen.label turn
        (spell .forkIn))) :
    ReturnChild turn x (turnJ turn zp).opposite := by
  obtain ⟨u, hu, rfl⟩ := star_return_recv turn r zp .forkIn trivial hface x hx hf
  rw [show zp.opposite = zm from rfl, Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
    Tile.Construction.Return.PeriodicReturnFibres.fork_stock_fibre, Finset.mem_singleton] at hu
  exact child_of turn .fork _ zp (by rw [hu]; rfl) rfl

/-- **Whole-U* outgoing law of every odd periodic-return role.** Every positive contact of a
framed periodic-return role with a tile of the actual U* stock is on its designated input face,
or with a framed periodic-return role whose designated input is the opposite face, or (last
terminal cell, `xm` output) with the framed seal cap on its `xp` input. -/
theorem positive_contact (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ ReturnChild turn x e.opposite ∨
      (x = Tile.Construction.Frames.Frozen.tile turn capTile ∧ e.opposite = turnJ turn xp) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  change (typedFaces r d).map spell = some l at hl
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn
      (spell q)) := hv
  cases r with
  | entrance i =>
    have hq' := hq
    change entranceTile i d = some q at hq'
    rw [entrance_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst hi
        exact fork_child turn (.entrance ⟨34, by decide⟩) x rfl hx hf
      · rw [if_neg h34] at hq hf
        have hi : i.val < 34 := by omega
        obtain ⟨hopp, hin⟩ := ent_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.entrance i) _ (.entrance (i.val + 1))
            trivial hq x hx hf
        rw [hopp, Tile.Construction.Return.PeriodicReturnFibres.family_entrance_fibre ⟨i.val, hi⟩,
          Finset.mem_singleton] at hu'
        exact child_of turn (.entrance ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)
  | fork =>
    rcases fork_some hq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      obtain ⟨u, hu', rfl⟩ := star_return_recv turn .fork ym .continuePort trivial hq x hx hf
      rw [show ym.opposite = yp from rfl,
          Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
        Tile.Construction.Return.PeriodicReturnFibres.continue_stock_fibre,
            Finset.mem_singleton] at hu'
      exact child_of turn (.middle ⟨0, by decide⟩) _ ym (by rw [hu']; rfl) rfl
    · right; left
      obtain ⟨u, hu', rfl⟩ := star_return_recv turn .fork xm .stopPort trivial hq x hx hf
      rw [show xm.opposite = xp from rfl,
          Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
        Tile.Construction.Return.PeriodicReturnFibres.stop_stock_fibre, Finset.mem_singleton] at hu'
      exact child_of turn (.terminal ⟨0, by decide⟩) _ xm (by rw [hu']; rfl) rfl
  | middle i =>
    have hq' := hq
    change middleTile i d = some q at hq'
    rw [middle_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst hi
        exact fork_child turn (.middle ⟨34, by decide⟩) x rfl hx hf
      · rw [if_neg h34] at hq hf
        have hi : i.val < 34 := by omega
        obtain ⟨hopp, hin⟩ := mid_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.middle i) _ (.middle (i.val + 1)) trivial hq
            x hx hf
        rw [hopp, Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
          Tile.Construction.Return.PeriodicReturnFibres.middle_stock_fibre ⟨i.val, hi⟩,
              Finset.mem_singleton] at hu'
        exact child_of turn (.middle ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)
  | terminal i =>
    have hq' := hq
    change terminalTile i d = some q at hq'
    rw [terminal_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst hi
        right; right
        exact ⟨star_exit_recv turn x hx hf, by rw [← turnJ_opp]; rfl⟩
      · right; left
        rw [if_neg h35] at hq hf
        have hi : i.val < 35 := by omega
        obtain ⟨hopp, hin⟩ := term_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.terminal i) _ (.terminal (i.val + 1))
            trivial hq x hx hf
        rw [hopp, Tile.Construction.Return.PeriodicReturnFibres.family_fibre_eq,
          Tile.Construction.Return.PeriodicReturnFibres.terminal_stock_fibre ⟨i.val, hi⟩,
              Finset.mem_singleton] at hu'
        exact child_of turn (.terminal ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    tileRaw (.ret turn r) = Tile.Construction.Prefix.PeriodicReturnContact.frameRole turn r := rfl

theorem tileRaw_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    tileRaw (.seal turn r) = Tile.Construction.Prefix.SealReceivers.frameRole turn r := rfl

theorem input_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    input (.ret turn r) = turnJ turn (Tile.Construction.Prefix.PeriodicReturnContact.roleIn r) := by
  simp only [input]

theorem input_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    input (.seal turn r) = turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF
        r) := by
  simp only [input]

/-- Periodic return: the terminal child is the first retained seal cap, input `xp`. -/
theorem return_case (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    Case (.ret turn r) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.PeriodicReturnContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.ret turn r', ?_, ?_⟩
    · rw [tileRaw_ret]; exact hx.symm
    · rw [input_ret]; exact hd.symm
  · refine Or.inr ⟨.seal turn (.cap Tile.Construction.Reset.SealDirectReturn.capZero), ?_, ?_⟩
    · rw [tileRaw_seal]; exact hx.symm
    · rw [input_seal, hd]; rfl

end Tile.Construction.Orientation.OddCore



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem of_odd {s : Tile.Construction.Orientation.OddCore.Src}
    (h : Tile.Construction.Orientation.OddCore.Case s) :
    SumCase (.odd s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem return_case_proof (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    SumCase (.odd (.ret turn r)) :=
  of_odd (Tile.Construction.Orientation.OddCore.return_case turn r)

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role),
    SumCase (.odd (.ret turn r)) :=
  @Tile.Construction.Orientation.OrientationCertificate.return_case_proof
end
