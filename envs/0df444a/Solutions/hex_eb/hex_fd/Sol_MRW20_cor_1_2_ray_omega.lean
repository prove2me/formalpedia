-- Prove2me | solution 1 for MRW20.cor_1_2_ray_omega
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T02:05:26.885207+00:00
-- url     : https://prove2.me/submissions/70228205-4ef3-4e62-897e-6e6e9ad64385

import Mathlib.Logic.Relation
import Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
import Definitions.hex_a0.hex_ee.Def_Tile_ATAM_LocalAttachment
import Definitions.hex_c1.hex_f9.Def_Tile_Geometry_Face
import Definitions.hex_1f.hex_21.Def_Tile_ATAM_Binding
import Definitions.hex_b1.hex_ff.Def_Tile_ATAM_Stability
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Theorems.hex_ec.hex_8a.Thm_MRW20_lemma_3_1
import Theorems.hex_6a.hex_85.Thm_MRW20_cor_1_2_ray

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Model.Dynamics
section

namespace Tile

namespace Model

namespace Dynamics

namespace OmegaRun

/-- Every finite stage of an omega run is reached by a finite prefix. -/
theorem finiteProduces_state {State : Type*} {M : Dynamics State}
    {initial : State} (run : M.OmegaRun initial) (n : Nat) :
    M.FiniteProduces initial (run.state n) := by
  induction n with
  | zero =>
      change Relation.ReflTransGen M.step initial (run.state 0)
      rw [run.start]
  | succ n ih =>
      exact ih.tail (by simpa [Nat.add_comm] using run.step n)

end OmegaRun

end Dynamics

end Model

end Tile



end

-- source: Tile.ATAM.Binding
section

namespace Tile

namespace ATAM

/-- Positive bonding is symmetric. -/
theorem Bonded.symm {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) :
    Bonded law assembly q p := by
  rcases h with ⟨f, rfl, rfl, hpositive⟩
  exact ⟨f.mate, rfl, by simp, (positiveBond_mate_iff law assembly f).mpr hpositive⟩

/-- Extending a configuration preserves every edge of its binding graph. -/
theorem Bonded.mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p q : Geometry.Position d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hbonded : Bonded law small p q) :
    Bonded law large p q := by
  rcases hbonded with ⟨f, hcell, hneighbor, hpositive⟩
  exact ⟨f, hcell, hneighbor, hpositive.mono hsub⟩

end ATAM

end Tile



end

-- source: Tile.ATAM.Connectivity
section

namespace Tile

namespace ATAM

/-- A configuration extension embeds the old support-restricted binding graph
into the new one. -/
theorem restrictedBonded_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large) :
    Geometry.RestrictedEdge (Bonded law small) small.support ≤
      Geometry.RestrictedEdge (Bonded law large) large.support := by
  intro p q h
  exact ⟨hsub.support_mono h.1, hsub.support_mono h.2.1,
    h.2.2.mono hsub⟩

/-- Temperature-one stability forces positive-bond connectivity.  The proof
colours a cell by reachability from one endpoint.  A disconnected endpoint
would produce a nontrivial cut, while every positive crossing of that cut
would extend the reachable component, a contradiction. -/
theorem bindingConnected_of_stable_one {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable 1 law assembly) :
    BindingConnected law assembly := by
  classical
  intro x hx y hy
  let edge := Geometry.RestrictedEdge (Bonded law assembly) assembly.support
  let side : Geometry.Window d := fun z =>
    decide (Relation.ReflTransGen edge x z)
  by_contra hxy
  have hxside : side x = true := by
    change decide (Relation.ReflTransGen edge x x) = true
    exact decide_eq_true Relation.ReflTransGen.refl
  have hyside : side y = false := by
    change ¬Relation.ReflTransGen edge x y at hxy
    change decide (Relation.ReflTransGen edge x y) = false
    exact decide_eq_false hxy
  have hcut : NontrivialCut assembly side :=
    ⟨⟨y, hy, hyside⟩, ⟨x, hx, hxside⟩⟩
  rcases hstable side hcut with ⟨edges, hedges, hweight⟩
  have hnonempty : edges.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hweight
    simp at hweight
  rcases hnonempty with ⟨f, hf⟩
  rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
  have hreachNeighbor : Relation.ReflTransGen edge x f.neighbor := by
    exact of_decide_eq_true htrue
  have hcell : f.cell ∈ assembly.support := by
    rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hneighbor : f.neighbor ∈ assembly.support := by
    rcases exists_neighbor_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hbonded : Bonded law assembly f.neighbor f.cell :=
    Bonded.symm ⟨f, rfl, rfl, hpositive⟩
  have hedge : edge f.neighbor f.cell := by
    exact ⟨hneighbor, hcell, hbonded⟩
  have hreachCell : Relation.ReflTransGen edge x f.cell :=
    hreachNeighbor.tail hedge
  have hcellTrue : side f.cell = true := by
    exact decide_eq_true hreachCell
  rw [hcellTrue] at hfalse
  contradiction

end ATAM

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every finite aTAM history preserves its initial configuration. -/
theorem FiniteProduces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.FiniteProduces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Configuration.isSubconfiguration_refl before.1
  | tail _ hstep ih => exact ih.trans (hstep.isSubconfiguration S)

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Typed
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

theorem mem_positions {w : TypedWord d PortState} {p : Position d} :
    p ∈ positions w ↔ ∃ n ∈ w, n.1 = p := by
  simp [positions]

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Compatible
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

/-- A value of `asm w` is a node of `w`. -/
theorem mem_of_asm_eq_some {w : TypedWord d PortState} {p : Position d}
    {t : TileType d PortState} (h : asm w p = some t) : (p, t) ∈ w := by
  induction w with
  | nil => simp at h
  | cons n w ih =>
      rw [asm_cons] at h
      by_cases hp : p = n.1
      · subst hp
        rw [Configuration.place_same] at h
        cases h
        exact List.mem_cons_self
      · rw [Configuration.place_of_ne _ _ hp] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- On a position-simple word every node is read back exactly. -/
theorem asm_of_mem {w : TypedWord d PortState} (hnd : (positions w).Nodup)
    {n : Node d PortState} (hn : n ∈ w) : asm w n.1 = some n.2 := by
  induction w with
  | nil => simp at hn
  | cons m w ih =>
      rw [positions_cons, List.nodup_cons] at hnd
      rw [asm_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · exact Configuration.place_same _ _ _
      · have hne : n.1 ≠ m.1 := by
          intro heq
          exact hnd.1 (heq ▸ mem_positions.mpr ⟨n, hn, rfl⟩)
        rw [Configuration.place_of_ne _ _ hne]
        exact ih hnd.2 hn

end TypedWord

open TypedWord

variable {Label : Type*} [DecidableEq Label]

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.MRW20.Definitions
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem mem_prefixPath_nodes {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay d law) (n : ℕ) : R.node n ∈ (R.prefixPath n).nodes := by
  simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  exact ⟨n, Nat.lt_succ_self n, rfl⟩

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Corollary12
section

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Inventory singletons are leaves of finite 2HAM production. -/
theorem singleton_producible
    (H : TwoHAM.System d Label)
    (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) :
    H.Producible (H.classOf (H.singletonAssembly p t ht)) :=
  .initial ⟨p, t, ht, rfl⟩

/-- Every tile in an occurring path belongs to the inventory. -/
theorem tile_mem_of_pathProducible
    (H : TwoHAM.System d Label)
    (P : TypedPath d H.glue.interactionLaw)
    (hP : H.PathProducible P) :
    ∀ z ∈ P.nodes, z.2 ∈ H.tileSet := by
  intro z hz
  rcases hP with ⟨A, _hA, α, _hclass, v, hcontains⟩
  exact α.2.1 _ _ (hcontains z hz)

/-- This raw-configuration lemma has no system parameter. -/
theorem nonoverlap_singleton_of_vacant
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    Nonoverlap α (ATAM.System.SingletonRoot.raw p t) := by
  intro q
  by_cases hqp : q = p
  · subst q
    exact Or.inl hfree
  · exact Or.inr (ATAM.System.SingletonRoot.raw_of_ne t hqp)

/-- Singleton overlay is the supplied fresh one-cell placement. -/
theorem overlay_singleton_eq_place
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    overlay α (ATAM.System.SingletonRoot.raw p t) =
      α.place p t := by
  have hfreeVal : α p = none := hfree
  funext q
  by_cases hqp : q = p
  · subst q
    simp only [overlay, hfreeVal,
      ATAM.System.SingletonRoot.raw_root,
      Configuration.place_same]
  · change
      (match α q with
        | some candidate => some candidate
        | none => ATAM.System.SingletonRoot.raw p t q) =
      (α.place p t) q
    rw [ATAM.System.SingletonRoot.raw_of_ne t hqp,
      Configuration.place_of_ne α t hqp]
    cases α q <;> rfl

/-- One actual aTAM step transfers from an already finitely producible
predecessor. The output subtype supplies stable-union legality. -/
theorem producible_step
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {α β : (H.singletonSeedATAM parent hparent).State}
    (hα : H.Producible
      (H.classOf (H.asAssembly parent hparent α)))
    (hstep : (H.singletonSeedATAM parent hparent).OneStep α β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  rcases hstep with ⟨p, t, ht, hfree, hβ⟩
  have htH : t ∈ H.tileSet := ht
  have hsingle :
      H.Producible (H.classOf (H.singletonAssembly p t htH)) :=
    H.singleton_producible p t htH
  have hcombine : H.Combines
      (H.classOf (H.asAssembly parent hparent α))
      (H.classOf (H.singletonAssembly p t htH))
      (H.classOf (H.asAssembly parent hparent β)) := by
    refine ⟨H.asAssembly parent hparent α,
      H.singletonAssembly p t htH,
      H.asAssembly parent hparent β,
      rfl, rfl, rfl, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · change Nonoverlap α.1
        ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero]
      exact nonoverlap_singleton_of_vacant α.1 p t hfree
    · change β.1 =
        overlay α.1
          ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero,
        overlay_singleton_eq_place α.1 p t hfree]
      exact hβ
  exact FinitelyProducible.combine hα hsingle hcombine

/-- Transfer precisely the displayed finite history from the singleton seed. -/
theorem producible_of_finiteProduces
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {β : (H.singletonSeedATAM parent hparent).State}
    (hβ : (H.singletonSeedATAM parent hparent).FiniteProduces
      (H.singletonSeedATAM parent hparent).seedState β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  let S := H.singletonSeedATAM parent hparent
  change Relation.ReflTransGen S.OneStep S.seedState β at hβ
  induction hβ with
  | refl =>
      have heq :
          H.asAssembly parent hparent S.seedState =
            H.singletonAssembly parent.1 parent.2 hparent := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact H.singleton_producible parent.1 parent.2 hparent
  | @tail middle finish hprefix hstep ih =>
      exact H.producible_step parent hparent ih hstep

end System

end TwoHAM

namespace ATAM

namespace Paths

namespace TypedPath

variable {d : ℕ} {PortState : Type*}
  {law : Model.InteractionLaw PortState}

end TypedPath

end Paths

end ATAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- The ray-source corollary follows from one prefix containing both
extent witnesses; the production meaning remains finite-prefix production. -/
theorem corollary_1_2_ray_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R :=
  _root_.MRW20.cor_1_2_ray H R hR hlarge

end MRW20

end Tile



end

-- source: Tile.MRW20.Corollary12Omega
section

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A value-exact description of a finite ray prefix identifies its raw
assembly with the compiled typed-word assembly. -/
theorem ray_prefix_eq_asm
    {law : Model.InteractionLaw (GluePort Label)}
    (R : TypedRay d law) (n : ℕ)
    (α : RawAssembly d (GluePort Label))
    (hexact : ∀ x t,
      α x = some t ↔ ∃ k, k ≤ n ∧ R.node k = (x, t)) :
    α = (R.prefixPath n).nodes.asm := by
  funext x
  cases hraw : α x with
  | none =>
      cases hasm : (R.prefixPath n).nodes.asm x with
      | none => rfl
      | some t =>
          have hmem : (x, t) ∈ (R.prefixPath n).nodes :=
            TypedWord.mem_of_asm_eq_some hasm
          rw [TypedRay.prefixPath_nodes] at hmem
          rcases List.mem_map.mp hmem with ⟨k, hk, hnode⟩
          have hkn : k ≤ n := by
            have hkrange := List.mem_range.mp hk
            omega
          have hvalue : α x = some t :=
            (hexact x t).mpr ⟨k, hkn, hnode⟩
          rw [hraw] at hvalue
          contradiction
  | some t =>
      rcases (hexact x t).mp hraw with ⟨k, hk, hnode⟩
      have hmem : (x, t) ∈ (R.prefixPath n).nodes := by
        rw [TypedRay.prefixPath_nodes]
        exact List.mem_map.mpr
          ⟨k, List.mem_range.mpr (by omega), hnode⟩
      have hvalue : (R.prefixPath n).nodes.asm x = some t :=
        TypedWord.asm_of_mem (R.prefixPath n).nodup hmem
      exact hvalue.symm

/-- Exact finite prefixes in one fixed frame.

The first ray node is the singleton seed. The tail ray adds one node
at each step. Stage n is precisely the original prefix through index n.
Each finite 2HAM history is obtained from that same aTAM run. -/
theorem exists_exact_ray_prefixes
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R) :
    ∃ f : ℕ → H.Assembly,
      (∀ n, H.Producible (H.classOf (f n))) ∧
      (∀ n, SubRaw (f n).1 (f (n + 1)).1) ∧
      (∀ n x t,
        (f n).1 x = some t ↔
          ∃ k, k ≤ n ∧ R.node k = (x, t)) ∧
      (∀ n, (f n).1 = (R.prefixPath n).nodes.asm) := by
  classical
  have hinventory : ∀ n, (R.node n).2 ∈ H.tileSet := by
    intro n
    exact H.tile_mem_of_pathProducible
      (R.prefixPath n) (hR n) (R.node n)
      (MRW20.mem_prefixPath_nodes R n)
  let S := H.singletonSeedATAM (R.node 0) (hinventory 0)
  let T : TypedRay d H.glue.interactionLaw :=
    { node := fun n => R.node (n + 1)
      injective := by
        intro i j hij
        have hsucc : i + 1 = j + 1 := R.injective hij
        omega
      step := fun n => R.step (n + 1) }
  have hanch : RayAnchored S S.seedState (R.node 0) T := by
    refine
      { parent_occupied := ?_
        parent_step := ?_
        inventory := ?_
        vacant := ?_ }
    · change ATAM.System.SingletonRoot.raw
        (R.node 0).1 (R.node 0).2 (R.node 0).1 =
          some (R.node 0).2
      exact ATAM.System.SingletonRoot.raw_root
        (R.node 0).1 (R.node 0).2
    · exact R.step 0
    · intro n
      exact hinventory (n + 1)
    · intro n
      change ATAM.System.SingletonRoot.raw
        (R.node 0).1 (R.node 0).2 (R.node (n + 1)).1 = none
      apply ATAM.System.SingletonRoot.raw_of_ne
      intro heq
      have hindex : n + 1 = 0 := R.injective heq
      omega
  let run : S.OmegaSequence S.seedState :=
    hanch.omegaSequence rfl
  have hstage :
      ∀ n, RayAnchored.Stage S S.seedState T n (run.state n) :=
    fun n => (hanch.stages rfl n).2
  have hfinite :
      ∀ n, S.FiniteProduces S.seedState (run.state n) := by
    intro n
    exact Model.Dynamics.OmegaRun.finiteProduces_state run n
  have hroot :
      ∀ n, (run.state n).1 (R.node 0).1 =
        some (R.node 0).2 := by
    intro n
    exact (ATAM.System.FiniteProduces.isSubconfiguration S (hfinite n))
      (R.node 0).1 (R.node 0).2
      (ATAM.System.SingletonRoot.raw_root
        (R.node 0).1 (R.node 0).2)
  let f : ℕ → H.Assembly := fun n =>
    H.asAssembly (R.node 0) (hinventory 0) (run.state n)
  have hexact :
      ∀ n x t, (f n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t) := by
    intro n x t
    change
      (run.state n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t)
    constructor
    · intro hx
      by_cases htail :
          ∃ k, k < n ∧ (R.node (k + 1)).1 = x
      · rcases htail with ⟨k, hk, hkx⟩
        have hplaced :
            (run.state n).1 (R.node (k + 1)).1 =
              some (R.node (k + 1)).2 :=
          (hstage n).placed k hk
        rw [hkx] at hplaced
        have htile : (R.node (k + 1)).2 = t :=
          Option.some.inj (hplaced.symm.trans hx)
        exact ⟨k + 1, by omega, Prod.ext hkx htile⟩
      · have hoff :
            (run.state n).1 x = S.seedState.1 x :=
          (hstage n).off x (by
            intro k hk heq
            exact htail ⟨k, hk, heq⟩)
        have hseed :
            ATAM.System.SingletonRoot.raw
              (R.node 0).1 (R.node 0).2 x = some t :=
          hoff.symm.trans hx
        have hpos : x = (R.node 0).1 := by
          by_contra hne
          rw [ATAM.System.SingletonRoot.raw_of_ne
            (R.node 0).2 hne] at hseed
          contradiction
        have htile : (R.node 0).2 = t := by
          rw [hpos, ATAM.System.SingletonRoot.raw_root] at hseed
          exact Option.some.inj hseed
        exact ⟨0, Nat.zero_le n, Prod.ext hpos.symm htile⟩
    · rintro ⟨k, hk, hnode⟩
      have hvalue :
          (run.state n).1 (R.node k).1 = some (R.node k).2 := by
        cases k with
        | zero => exact hroot n
        | succ k =>
            exact (hstage n).placed k (by omega)
      rw [hnode] at hvalue
      exact hvalue
  refine ⟨f, ?_, ?_, hexact, ?_⟩
  · intro n
    exact H.producible_of_finiteProduces
      (R.node 0) (hinventory 0) (hfinite n)
  · intro n x t hx
    exact (ATAM.System.OneStep.isSubconfiguration S (run.step n))
      x t hx
  · intro n
    exact ray_prefix_eq_asm R n (f n).1 (hexact n)

/-- A nested sequence of legal, finitely produced concrete assemblies has
a legal temperature-one pointwise union in the separate omega semantics.
The stability proof passes through positive-bond connectivity. -/
theorem omegaLimit_of_nested
    (H : TwoHAM.System d Label)
    (f : ℕ → H.Assembly)
    (hprod : ∀ n, H.Producible (H.classOf (f n)))
    (hmono : ∀ n, SubRaw (f n).1 (f (n + 1)).1) :
    ∃ α : H.Assembly,
      H.OmegaLimit α ∧
        ∀ x t, α.1 x = some t ↔ ∃ n, (f n).1 x = some t := by
  let chain :
      Configuration.OmegaChain (Position d)
        (TileType d (GluePort Label)) :=
    { state := fun n => (f n).1
      mono_succ := hmono }
  have huses : UsesOnly H.tileSet chain.limit := by
    intro x t hx
    rcases (chain.limit_eq_some_iff x t).mp hx with ⟨n, hn⟩
    exact (f n).2.1 x t hn
  have hassembly : IsAssembly chain.limit := by
    constructor
    · exact chain.limit_support_nonempty (n := 0)
        (f 0).2.2.1.nonempty
    · exact chain.connectedWithin_limit
        (fun n => (f n).2.2.1.connected)
  have hbinding :
      BindingConnected H.glue.interactionLaw chain.limit := by
    intro x hx y hy
    rw [chain.support_limit, Set.mem_iUnion] at hx hy
    rcases hx with ⟨m, hm⟩
    rcases hy with ⟨n, hn⟩
    let k := max m n
    have hmk : m ≤ k := Nat.le_max_left m n
    have hnk : n ≤ k := Nat.le_max_right m n
    have hxk : x ∈ (chain.state k).support :=
      (chain.mono hmk).support_mono hm
    have hyk : y ∈ (chain.state k).support :=
      (chain.mono hnk).support_mono hn
    have hconnected :
        BindingConnected H.glue.interactionLaw (chain.state k) :=
      bindingConnected_of_stable_one (f k).2.2.2
    have hpath := hconnected hxk hyk
    exact Relation.ReflTransGen.mono
      (restrictedBonded_mono
        (law := H.glue.interactionLaw)
        (chain.stage_le_limit k))
      x y hpath
  have hstable : Stable 1 H.glue.interactionLaw chain.limit :=
    stable_one_of_bindingConnected hbinding
  let α : H.Assembly :=
    ⟨chain.limit, huses, hassembly, hstable⟩
  have hunion :
      ∀ x t, α.1 x = some t ↔ ∃ n, (f n).1 x = some t := by
    intro x t
    exact chain.limit_eq_some_iff x t
  exact ⟨α, ⟨f, hprod, hmono, hunion⟩, hunion⟩

/-- The legal pointwise union of exact prefixes is exactly the original
ray. All representatives use the original frame; the translation is zero. -/
theorem omegaRayProducible_of_exact_prefixes
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (f : ℕ → H.Assembly)
    (hprod : ∀ n, H.Producible (H.classOf (f n)))
    (hmono : ∀ n, SubRaw (f n).1 (f (n + 1)).1)
    (hexact :
      ∀ n x t, (f n).1 x = some t ↔
        ∃ k, k ≤ n ∧ R.node k = (x, t)) :
    H.OmegaRayProducible R := by
  obtain ⟨α, halimit, hunion⟩ :=
    H.omegaLimit_of_nested f hprod hmono
  refine ⟨α, halimit, 0, ?_⟩
  intro x t
  constructor
  · intro hx
    rcases (hunion x t).mp hx with ⟨n, hn⟩
    rcases (hexact n x t).mp hn with ⟨k, hkn, hk⟩
    exact ⟨k, by simpa only [sub_zero] using hk⟩
  · rintro ⟨k, hk⟩
    apply (hunion x t).mpr
    refine ⟨k, (hexact k x t).mpr ⟨k, le_rfl, ?_⟩⟩
    simpa only [sub_zero] using hk

/-- Occurrence-based prefix production supplies inventory membership.
An exact sequence is then constructed in one fixed frame and its legal
union witnesses the separately defined omega production predicate. -/
theorem prefixRayProducible_to_omega
    (H : TwoHAM.System d Label)
    (R : TypedRay d H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R) :
    H.OmegaRayProducible R := by
  obtain ⟨f, hprod, hmono, hexact, _hasm⟩ :=
    H.exists_exact_ray_prefixes R hR
  exact H.omegaRayProducible_of_exact_prefixes
    R f hprod hmono hexact

/-- The same pumped word acquires a coherent exact-ray omega witness. -/
theorem omegaPumpable_of_prefixPumpable
    (H : TwoHAM.System d Label)
    {P : TypedPath d H.glue.interactionLaw}
    (hP : H.PrefixPumpable P) :
    H.OmegaPumpable P := by
  rcases hP with ⟨i, j, hij, hj, R, hword, hprefix⟩
  exact ⟨i, j, hij, hj, R, hword,
    H.prefixRayProducible_to_omega R hprefix⟩

/-- Preserve the chosen source prefix and upgrade its pumping witness. -/
theorem rayOmegaPumpable_of_rayPrefixPumpable
    (H : TwoHAM.System d Label)
    {R : TypedRay d H.glue.interactionLaw}
    (hR : H.RayPrefixPumpable R) :
    H.RayOmegaPumpable R := by
  rcases hR with ⟨j, hj⟩
  exact ⟨j, H.omegaPumpable_of_prefixPumpable hj⟩

end System

end TwoHAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- The optional omega conclusion for a prefix-producible ray source. -/
theorem corollary_1_2_ray_omega_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayOmegaPumpable R ∨ H.RayFragile2HAM R := by
  rcases corollary_1_2_ray_of_shieldLemma
      shieldLemma H R hR hlarge with hpump | hfragile
  · exact Or.inl (H.rayOmegaPumpable_of_rayPrefixPumpable hpump)
  · exact Or.inr hfragile

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (R : Tile.ATAM.Paths.TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayOmegaPumpable R ∨ H.RayFragile2HAM R :=
  Tile.MRW20.corollary_1_2_ray_omega_of_shieldLemma MRW20.lemma_3_1 H R hR hlarge
