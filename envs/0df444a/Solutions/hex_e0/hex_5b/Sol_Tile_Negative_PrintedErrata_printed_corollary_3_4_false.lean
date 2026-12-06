-- Prove2me | solution 1 for Tile.Negative.PrintedErrata.printed_corollary_3_4_false
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:19:57.2536+00:00
-- url     : https://prove2.me/submissions/555c3110-d750-45d3-9c00-165b857a5224

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Definitions.hex_d0.hex_3b.Def_Tile_Negative_PrintedErrata

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Assembly.Configuration
section

namespace Tile

namespace Configuration

/-- Pointwise extension is antisymmetric. -/
theorem IsSubconfiguration.antisymm {ι α : Type*}
    {a b : Configuration ι α}
    (hab : IsSubconfiguration a b) (hba : IsSubconfiguration b a) :
    a = b := by
  funext p
  cases ha : a p with
  | none =>
      cases hb : b p with
      | none => rfl
      | some value =>
          have := hba p value hb
          rw [ha] at this
          contradiction
  | some value =>
      exact (hab p value ha).symm

end Configuration

end Tile



end

-- source: Tile.Assembly.Omega
section

namespace Tile

namespace Configuration

namespace OmegaChain

variable {location payload : Type*}

/-- The limit is the least common extension of all stages. -/
theorem limit_least (chain : OmegaChain location payload)
    {upper : Configuration location payload}
    (hupper : ∀ n, IsSubconfiguration (chain.state n) upper) :
    IsSubconfiguration chain.limit upper := by
  intro p value hvalue
  rcases (chain.limit_eq_some_iff p value).mp hvalue with ⟨n, hn⟩
  exact hupper n p value hn

end OmegaChain

end Configuration

end Tile



end

-- source: Tile.ATAM.System
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every source-facing global one-step satisfies the local threshold test at
its unique added cell. -/
theorem OneStep.exists_canAttach (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    ∃ p tile, S.CanAttach before p tile := by
  rcases h with ⟨p, tile, htile, hfree, hafter⟩
  refine ⟨p, tile, htile, hfree, ?_⟩
  apply (stable_place_iff_attachmentStrength
    before.2.2.2 before.2.2.1.nonempty hfree).mp
  rw [← hafter]
  exact after.2.2.2

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Terminal
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Source terminality is equivalent to failure of every local attachment
candidate. -/
theorem terminal_iff_no_canAttach (S : System d Label)
    (assembly : S.State) :
    S.Terminal assembly ↔
      ∀ p tile, ¬S.CanAttach assembly p tile := by
  constructor
  · intro hterminal p tile hattach
    exact hterminal (S.attachState assembly p tile hattach)
      (S.canAttach_oneStep assembly p tile hattach)
  · intro hnone after hstep
    rcases hstep.exists_canAttach S with ⟨p, tile, hattach⟩
    exact hnone p tile hattach

end System

end ATAM

end Tile



end

-- source: Tile.Movies.Counterexamples.TranslatedSeed
section

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeed

open ATAM

/-- A blank candidate receives zero attachment strength in every state. -/
theorem attachmentStrength_blank (state : system.State)
    (p : Geometry.Position 2) :
    attachmentStrength system.glue.interactionLaw state.1 p blankTile = 0 := by
  unfold attachmentStrength
  apply Finset.sum_eq_zero
  intro direction _
  unfold contribution
  cases state.1 (Geometry.Position.translate direction.step p) <;>
    simp [bondStrength, blankTile, system, gluePhysics,
      GluePhysics.interactionLaw]

/-- No inventory tile can attach to any legal state of the system. -/
theorem not_canAttach (state : system.State) (p : Geometry.Position 2)
    (tile : TileType 2 (GluePort Label)) :
    ¬system.CanAttach state p tile := by
  intro hattach
  have htile : tile = blankTile := by
    simpa [system, tileSet] using hattach.1
  subst tile
  have hzero := attachmentStrength_blank state p
  have hstrength := hattach.2.2
  change 1 ≤
    attachmentStrength system.glue.interactionLaw state.1 p blankTile at hstrength
  rw [hzero] at hstrength
  exact (Nat.not_succ_le_zero 0 hstrength).elim

/-- Every legal state is terminal because the inventory contains only the
blank tile. -/
theorem terminal (state : system.State) : system.Terminal state :=
  (system.terminal_iff_no_canAttach state).2 (not_canAttach state)

/-- Every production from the anchored seed is reflexive.  The omega case is
impossible because an omega sequence requires a genuine first attachment. -/
theorem produces_eq_seed {finish : system.State}
    (hproduces : system.Produces system.seedState finish) :
    finish = system.seedState := by
  rcases hproduces with hfinite | homega
  · change Relation.ReflTransGen system.OneStep system.seedState finish at hfinite
    induction hfinite with
    | refl => rfl
    | @tail middle last _ hstep _ =>
        exact (terminal middle last hstep).elim
  · rcases homega with ⟨run, _⟩
    exact (terminal (run.state 0) (run.state 1) (run.step 0)).elim

/-- The whole anchored seed lies on the retained shore of the first window. -/
theorem seed_on_left_shore : system.seed.support ⊆ window.shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, window, origin]

/-- The same anchored seed also lies on the retained shore of the translated
window. -/
theorem seed_on_translated_left_shore :
    system.seed.support ⊆ (window.translate shift).shore false := by
  rw [show system.seed = rawSeed by rfl, rawSeed_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  simp [Geometry.Window.shore, Geometry.Window.translate, window, origin,
    shift]

/-- Global translation moves the only seed tile away from its required
anchored coordinate. -/
theorem printedSecondHybrid_origin : printedSecondHybrid origin = none := by
  change rawSeed (origin - (-shift)) = none
  apply rawSeed_of_ne
  intro heq
  have hcoord := congrFun heq 0
  simp [origin, shift] at hcoord

/-- The printed second hybrid is not producible despite the equal source
movies.  This is a theorem-level counterexample, not merely a failure of the
paper's pseudocode. -/
theorem printed_second_hybrid_not_producible :
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid := by
  rintro ⟨finish, hproduces, hraw⟩
  have hfinish := produces_eq_seed hproduces
  subst finish
  have horigin := congrFun hraw origin
  rw [show system.seedState.1 = rawSeed by rfl, rawSeed_origin,
    printedSecondHybrid_origin] at horigin
  contradiction

end TranslatedSeed

end Counterexamples

end Movies

end Tile



end

-- source: Tile.Movies.BondGeneral
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace StepFamily

variable {α : Type*} {P : ℕ → List α}

end StepFamily

namespace StagedHistory

variable {S : System d Label} (history : StagedHistory S)

theorem state_le_limitRaw (n : ℕ) :
    Configuration.IsSubconfiguration (history.state n).1 history.limitRaw :=
  history.toOmegaChain.stage_le_limit n

end StagedHistory

/-- The staged result of a finite run is its final assembly. -/
theorem StagedHistory.ofFinite_limitRaw {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) :
    (StagedHistory.ofFinite run).limitRaw = final.1 := by
  let history := StagedHistory.ofFinite run
  have hlast : history.state placements.length = final := by
    have hrun := history.run placements.length
    change S.PlacementRun S.seedState (placements.take placements.length) _
      at hrun
    rw [List.take_length] at hrun
    exact System.PlacementRun.final_unique S hrun run
  apply Configuration.IsSubconfiguration.antisymm
  · apply history.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (history.state n).1 final.1
    have hrun := run
    rw [← List.take_append_drop n placements] at hrun
    obtain ⟨middle, hfirst, hsecond⟩ :=
      System.PlacementRun.splitAppend S _ _ hrun
    have hmiddle : middle = history.state n :=
      System.PlacementRun.final_unique S hfirst (history.run n)
    subst hmiddle
    exact hsecond.isSubconfiguration S
  · have hle := history.state_le_limitRaw placements.length
    rw [hlast] at hle
    exact hle

/-- Finite prefixes of a finite run's staged bond submovie are the prefixes of
its whole bond submovie. -/
theorem ofFinite_bondPrefix_iff {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d) (candidate : List (Batch d Label)) :
    (∃ n, candidate <+: (StagedHistory.ofFinite run).bondPrefix window n) ↔
      candidate <+: bondTrace S.glue final.1 (movieOf placements window) := by
  unfold StagedHistory.bondPrefix
  rw [StagedHistory.ofFinite_limitRaw]
  constructor
  · rintro ⟨n, hn⟩
    have htake : placements.take n <+: placements := List.take_prefix n _
    exact hn.trans ((htake.filterMap _).filterMap _)
  · intro h
    refine ⟨placements.length, ?_⟩
    change candidate <+: bondTrace S.glue final.1
      (movieOf (placements.take placements.length) window)
    rw [List.take_length]
    exact h

/-- For two finite histories, bond-submovie agreement is implied by the
literal equation used in `finiteBondWindowSplice_of_bondTrace`. -/
theorem bondMoviesAgree_of_finite (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hmovie : bondTrace S.glue leftFinal.1 (movieOf leftPlacements window) =
      translate (-translation) (bondTrace S.glue rightFinal.1
        (movieOf rightPlacements (window.translate translation)))) :
    BondMoviesAgreeUpToTranslation S
      (.finite leftFinal leftPlacements leftRun)
      (.finite rightFinal rightPlacements rightRun) window translation := by
  intro candidate
  change (∃ n, candidate <+: (StagedHistory.ofFinite leftRun).bondPrefix
      window n) ↔
    (∃ n, translate translation candidate <+:
      (StagedHistory.ofFinite rightRun).bondPrefix
        (window.translate translation) n)
  rw [ofFinite_bondPrefix_iff, ofFinite_bondPrefix_iff, hmovie]
  constructor
  · intro h
    have hmap := h.map (Batch.translate translation)
    change translate translation candidate <+:
      translate translation (translate (-translation) _) at hmap
    rwa [translate_neg_left] at hmap
  · intro h
    have hmap := h.map (Batch.translate (-translation))
    change translate (-translation) (translate translation candidate) <+:
      translate (-translation) _ at hmap
    rwa [translate_neg] at hmap

end

end Movies

end Tile



end

-- source: Tile.Negative.PrintedErrata
section

set_option autoImplicit false

namespace Tile

namespace Negative

namespace PrintedErrata

open ATAM

open Simulation

open Movies

open Movies.Counterexamples

noncomputable section

universe u

@[simp]
theorem printedSecondHybridRaw_of_false
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = false) :
    printedSecondHybridRaw window translation left right p =
      right.translate (-translation) p := by
  simp [printedSecondHybridRaw, hside]

@[simp]
theorem printedSecondHybridRaw_of_true
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = true) :
    printedSecondHybridRaw window translation left right p = left p := by
  simp [printedSecondHybridRaw, hside]

/-- Both literal bond-forming submovies in the counterexample are empty.
This is the Corollary 3.4 hypothesis that was not previously packaged with
the translated-seed refutation. -/
theorem translatedSeed_bond_submovies_empty :
    bondTrace TranslatedSeed.system.glue
        TranslatedSeed.system.seedState.1
        (movieOf ([] : List TranslatedSeed.system.Placement)
          TranslatedSeed.window) = [] ∧
      bondTrace TranslatedSeed.system.glue
        TranslatedSeed.system.seedState.1
        (movieOf ([] : List TranslatedSeed.system.Placement)
          (TranslatedSeed.window.translate TranslatedSeed.shift)) = [] := by
  constructor <;> rfl

/-- Hence the two finite sources satisfy the repository's literal
bond-submovie agreement relation at `shift`. -/
theorem translatedSeed_bond_submovies_agree :
    BondMoviesAgreeUpToTranslation TranslatedSeed.system
      translatedSeedSource translatedSeedSource
      TranslatedSeed.window TranslatedSeed.shift := by
  unfold translatedSeedSource
  apply bondMoviesAgree_of_finite TranslatedSeed.system
    TranslatedSeed.window TranslatedSeed.shift
    TranslatedSeed.seedRun TranslatedSeed.seedRun
  rw [translatedSeed_bond_submovies_empty.1,
    translatedSeed_bond_submovies_empty.2]
  rfl

/-- On the counterexample, the generic literal second hybrid is exactly the
already kernel-refuted `TranslatedSeed.printedSecondHybrid`. -/
theorem translatedSeed_printedSecondHybridRaw :
    printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed =
      TranslatedSeed.printedSecondHybrid := by
  funext p
  cases hside : TranslatedSeed.window p with
  | false =>
      rw [printedSecondHybridRaw_of_false
        TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed hside]
      rfl
  | true =>
      have hp : p ≠ TranslatedSeed.origin := by
        intro hp
        subst p
        norm_num [TranslatedSeed.window, TranslatedSeed.origin] at hside
      have hpone : 1 ≤ p 0 := by
        simpa [TranslatedSeed.window] using hside
      have htranslated :
          p - (-TranslatedSeed.shift) ≠ TranslatedSeed.origin := by
        intro heq
        have hx := congrFun heq (0 : Fin 2)
        simp [TranslatedSeed.shift, TranslatedSeed.origin] at hx
        omega
      rw [printedSecondHybridRaw_of_true
        TranslatedSeed.window TranslatedSeed.shift
        TranslatedSeed.rawSeed TranslatedSeed.rawSeed hside]
      change TranslatedSeed.rawSeed p =
        TranslatedSeed.rawSeed (p - (-TranslatedSeed.shift))
      rw [TranslatedSeed.rawSeed_of_ne hp,
        TranslatedSeed.rawSeed_of_ne htranslated]

/-- **Printed Corollary 3.4 is false.**

Both source histories are the zero-placement seed run.  Their bond-forming
submovies are empty, both seed-shore hypotheses hold, but the printed second
hybrid translates the unique anchored seed tile and is not producible. -/
theorem printed_corollary_3_4_false_proof :
    ¬ PrintedCorollaryThreeFour.{0} := by
  intro hliteral
  unfold PrintedCorollaryThreeFour at hliteral
  have houtputs :=
    hliteral TranslatedSeed.system TranslatedSeed.window
      TranslatedSeed.shift translatedSeedSource translatedSeedSource
      TranslatedSeed.seed_on_left_shore
      TranslatedSeed.seed_on_translated_left_shore
      translatedSeed_bond_submovies_agree
  rcases houtputs.2 with ⟨finish, hproduces, hraw⟩
  apply TranslatedSeed.printed_second_hybrid_not_producible
  refine ⟨finish, hproduces, ?_⟩
  calc
    finish.1 =
        printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
          (translatedSeedSource.resultRaw TranslatedSeed.system)
          (translatedSeedSource.resultRaw TranslatedSeed.system) := hraw
    _ = printedSecondHybridRaw TranslatedSeed.window TranslatedSeed.shift
          TranslatedSeed.rawSeed TranslatedSeed.rawSeed := by
        rw [translatedSeedSource_resultRaw]
    _ = TranslatedSeed.printedSecondHybrid :=
      translatedSeed_printedSecondHybridRaw

end

end PrintedErrata

end Negative

end Tile



end

section
universe u
open Tile in
open Tile.Negative in
open Tile.Negative.PrintedErrata in
open Tile.ATAM in
open Tile.Simulation in
open Tile.Movies in
open Tile.Movies.Counterexamples in
theorem solution :
    ¬ PrintedCorollaryThreeFour.{0} :=
  @Tile.Negative.PrintedErrata.printed_corollary_3_4_false_proof
end
