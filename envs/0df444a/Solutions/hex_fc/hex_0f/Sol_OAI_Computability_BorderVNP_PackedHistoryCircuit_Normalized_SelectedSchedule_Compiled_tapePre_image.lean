-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapePre_image
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:02:12.233495+00:00
-- url     : https://prove2.me/submissions/1cc5d1cb-beed-4852-8534-3628aaee37b8

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Retained sites keep their exact integer ID under subdivision. -/
theorem subdivide_old (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (v : N.Site) :
    ((old.subdivide r extra fits).site (.inl v)).val = (old.site v).val := rfl

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRekey
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

/-- Keys outside the true site's image have no record, including keys in unused rectangle slots. -/
theorem Schema.Block.fresh (h : S.Block x key records) (a : ℕ) (outside : ∀ v, key v ≠ a) :
    S.atSite x a = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  by_cases enabled : x (.inl (r,.inl ())) = true
  · obtain ⟨v,hv⟩ := h.owners r hr enabled
    simp [enabled,hv,outside]
  · simp [enabled]

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionIncoming
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide routes

private theorem src_at_old (e : N.Edge) (k : Fin (routes.interior e + 1)) :
    (G).src ⟨e,k⟩ = .inl v ↔ k = 0 ∧ N.src e = v := by
  induction k using Fin.cases with
  | zero => simp [Network.subdivide]
  | succ k => simp [Network.subdivide]

variable [Fintype P]

variable {m n np : ℕ} (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

omit [Fintype σ] in
private theorem positive_eval (r : Old m np) (x : σ → Bool) :
    (positive F r).eval x = true ↔ 0 < value (x ∘ widthPins F r) := by
  have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (widthPins F r j)) (fun _ => .const false) x
  simp only [wordValue,StatementCircuit.Expr.eval,OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value] at h
  simpa only [positive,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero,Function.comp_def] using not_congr h

omit [Fintype σ] in
private theorem distinct_eval (e : Fin m) (x : σ → Bool) :
    (distinct F e).eval x = true ↔
      value (x ∘ F.oldPtr (Layer.edgeEnd e true)) ≠ value (x ∘ F.oldPtr (Layer.edgeEnd e false)) := by
  have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd e true) j))
    (fun j => .input (F.oldPtr (Layer.edgeEnd e false) j)) x
  simpa only [distinct,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,wordValue,
    Function.comp_def] using not_congr h

/-- Exact sparse row acceptance for any input bit assignment. -/
theorem source_enable (r : Row m np extra) (x : σ → Bool) :
    (source F).eval x (r,.inl ()) = true ↔ r.elim (fun z => 0 < value (x ∘ widthPins F z) ∧
      z.elim (fun p => p.2 = true ∨ value (x ∘ F.oldPtr (Layer.edgeEnd p.1 true)) ≠
        value (x ∘ F.oldPtr (Layer.edgeEnd p.1 false))) (fun _ => True))
      (fun p => x (F.present (hop p.1 p.2.succ)) = true) := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with (⟨e,side⟩ | p) | ⟨e,k⟩
  · cases side <;> simp [source,expr,ini,enable,StatementCircuit.Expr.eval,positive_eval,distinct_eval]
  · simp [source,expr,ini,enable,positive_eval]
  · simp [source,expr,enable,StatementCircuit.Expr.eval]

/-- The actual returned ownership field agrees with the successor endpoint table. -/
theorem source_owner (r : Row m np extra) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inl j))) = owner F x r := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  cases r with
  | inl r => simp [source,expr,ini,owner,fetch_eval,Function.comp_def]
  | inr z => rcases z with ⟨e,k⟩; simp [source,expr,owner,StatementCircuit.Expr.eval,Function.comp_def]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeSections
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A complete initial or retained public site tape is already a physical section. -/
theorem Schema.Image.toSection {x : Pins R B d → Bool} {id : V ↪ ℕ} {sites : V → Site}
    (h : S.Image x id sites) : S.Section x id (fun v => (sites v).rows) := ⟨h.owners,h.records⟩

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionRelayCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

omit [Fintype P] in
private theorem from_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).src ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (rightHop N routes j).val := by
  induction t using Fin.cases with
  | zero => intro h; cases h
  | succ u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.cases_succ] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem apart : leftHop N routes j ≠ rightHop N routes j := by
  intro same
  have h := congrArg (fun c : Incident G (.inr j) => c.val.2.val) same
  change j.2.val = j.2.val+1 at h
  omega

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Cover Shortening Shortening.PublicCapacity CellAddressCircuit PackedHistoryCircuit.RouteRows
open scoped Classical

variable {D np extra : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {s : Shape}
    (old : Rows s N) (routes : N.WireRoutes) (fit : ∀ e, routes.interior e ≤ extra)
local notation "G" => N.subdivide routes

private theorem hop_name (e : N.Edge) (k : Fin (routes.interior e+1)) :
    (old.subdivide routes extra fit).edge ⟨e,k⟩ = hop (old.edge e) (k.castLE (Nat.succ_le_succ (fit e))) := Fin.ext rfl

/-- Precisely the first through last actual hops are occupied, including hop zero
of a frozen cable. A hole in the old directory has an entirely empty stripe. -/
theorem hop_live_iff (u : Fin s.edges) (k : Fin (extra+1)) :
    hop u k ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ k.val ≤ routes.interior e := by
  constructor
  · rintro ⟨⟨e,j⟩,h⟩
    have eq := (edgeIndex _ _).injective ((hop_name old routes fit e j).symm.trans h)
    have hj : j.val = k.val := congrArg (fun t => t.2.val) eq
    exact ⟨e,congrArg Prod.fst eq,hj ▸ Nat.le_of_lt_succ j.isLt⟩
  · rintro ⟨e,rfl,hle⟩
    let j : Fin (routes.interior e+1) := ⟨k.val,Nat.lt_succ_of_le hle⟩
    exact ⟨⟨e,j⟩,(hop_name old routes fit e j).trans (congrArg (hop (old.edge e)) (Fin.ext rfl))⟩

/-- The gate for a relay checks its successor cable's occupancy. -/
theorem relay_live_iff (u : Fin s.edges) (j : Fin extra) :
    hop u j.succ ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ j.val < routes.interior e := by
  exact hop_live_iff old routes fit u j.succ

/-- On a real cable, the public final-hop bit measures whether the entire stripe is occupied. -/
theorem last_live_iff (e : N.Edge) :
    hop (old.edge e) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge ↔ routes.interior e = extra := by
  rw [hop_live_iff]
  constructor
  · rintro ⟨a,he,hle⟩
    obtain rfl := old.edge.injective he
    exact Nat.le_antisymm (fit a) hle
  · intro h
    exact ⟨e,rfl,h.ge⟩

/-- The geodesic subdivision's number of inserted sites is either zero or the
entire public stripe width, including the case of a zero-width stripe. -/
theorem siteRoutes_length {K I : Type*} [Fintype I] {d : ℕ} {L : ℝ} {p : Pack D P bits K}
    (r : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (r.routes h).interior e = 0 ∨ (r.routes h).interior e = ⌈L/h⌉₊ := by
  by_cases ha : r.active e = true <;> simp [SiteRoutes.routes,ha]

/-- The retained cable row selects the very same end used by the intrinsic
canonical incidence view. This also covers an inactive cable with no interior sites. -/
theorem old_target_eq (v : N.Site) (e : Incident N v) (long : Bool)
    (shape : routes.interior e.val = 0 ∨ routes.interior e.val = extra)
    (present : long = true ↔ hop (old.edge e.val) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge) :
    oldTarget (np := np) (.inl (old.edge e.val,decide (N.src e.val = v))) long =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (endpoint N routes v e).val)
        (decide ((G).src (endpoint N routes v e).val = .inl v)) := by
  have length : routes.interior e.val = if long then extra else 0 := by
    have both := present.trans (last_live_iff old routes fit e.val)
    cases long with
    | false => exact shape.resolve_right (fun h => Bool.false_ne_true (both.mpr h))
    | true => exact both.mp rfl
  by_cases hs : N.src e.val = v
  · have hnew : (G).src (endpoint N routes v e).val = .inl v := by simp [endpoint,hs,Network.subdivide]
    rw [decide_eq_true hnew,decide_eq_true hs]
    simp only [hs,oldTarget,ite_true,endpoint,dite_true]
    exact congrArg (fun r => Layer.edgeEnd (n := np) r true) (hop_name old routes fit e.val 0).symm
  · have hnew : (G).src (endpoint N routes v e).val ≠ .inl v := by
      rw [endpoint,dite_eq_right hs]
      intro h
      exact hs ((OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.src_at_old N routes v _ _).mp h).2
    rw [decide_eq_false hnew,decide_eq_false hs]
    simp only [hs,oldTarget,ite_false,Bool.false_eq_true,endpoint,dite_false]
    rw [hop_name]
    apply congrArg (fun r => Layer.edgeEnd r false)
    apply congrArg (hop (old.edge e.val))
    apply Fin.ext
    cases long <;> exact length.symm

variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- The relay's first word comes from the destination view of the predecessor hop. -/
theorem relay_left_eq :
    relayLeft (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (leftHop N routes j).val) (decide ((G).src (leftHop N routes j).val = .inr j)) := by
  have h : (G).src (leftHop N routes j).val ≠ .inr j := by
    intro he
    exact apart N routes j (Subtype.ext (from_relay N routes j _ _ he))
  rw [decide_eq_false h]
  exact congrArg (fun i => Layer.edgeEnd i false) (hop_name old routes fit j.1 j.2.castSucc).symm

/-- The relay's second word comes from the source view of the successor hop. -/
theorem relay_right_eq :
    relayRight (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (rightHop N routes j).val) (decide ((G).src (rightHop N routes j).val = .inr j)) := by
  have h : (G).src (rightHop N routes j).val = .inr j := by simp [rightHop,Network.subdivide]
  rw [decide_eq_true h]
  exact congrArg (fun i => Layer.edgeEnd i true) (hop_name old routes fit j.1 j.2.succ).symm

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEndpointFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (OAI.Computability.BorderVNP.Shortening.PublicEndpoints.storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateActive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

variable {C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)

local notation3 (prettyPrint := false) "input" => inputs oldF newF work extent present

private theorem active_old (r : Old s.edges np) :
    (input).eval x (.inl r,.inl ()) = true ↔
      r.elim (fun p => 0 < value (x ∘ oldF.edgeWidth p.1) ∧ (p.2=true ∨
        value (x ∘ oldF.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ oldF.ptr (Layer.edgeEnd p.1 false))))
        (fun p => 0 < value (x ∘ oldF.portWidth p)) := by
  rw [inputs,Frame.subst_eval,source_enable]
  cases r <;> simp [widthPins,tableFields,table,Function.comp_def]

include oldData in
/-- There are no spurious old commands. Every enabled candidate is the unique
stable name of a true nonempty old incidence, and every such incidence is enabled. -/
theorem old_enabled_iff (a : Old s.edges np) :
    (input).eval x (.inl a,.inl ()) = true ↔
      ∃ v, ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ nameOld old portID v r = a := by
  rw [active_old oldF newF work extent present]
  constructor
  · intro live
    rcases a with ⟨i,side⟩ | i
    · obtain ⟨hw,hs⟩ := live
      obtain ⟨e,rfl⟩ : i ∈ Set.range old.edge := by
        by_contra h
        exact (Nat.ne_of_gt hw) (oldData.edgeHole i h)
      have width : 0 < N.width e := (oldData.edge e) ▸ hw
      cases side with
      | true =>
        exact ⟨N.src e,.inl ⟨e,.inl rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.src e)) = _; simp⟩
      | false =>
        have diff := hs.resolve_left (by simp)
        have ne : N.src e ≠ N.dst e := by
          intro same
          exact diff ((oldData.src e).trans ((congrArg (fun v => (oldF.sites (old.site v)).val) same).trans (oldData.dst e).symm))
        exact ⟨N.dst e,.inl ⟨e,.inr rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.dst e)) = _; rw [decide_eq_false ne]⟩
    · obtain ⟨p,rfl⟩ : i ∈ Set.range portID := by
        by_contra h
        exact (Nat.ne_of_gt live) (oldData.portHole i h)
      refine ⟨N.attach p,.inr ⟨p,rfl⟩,?_,rfl⟩
      change 0 < value (x ∘ oldF.portWidth (portID p)) at live
      exact live.trans_eq (oldData.port p)
  · rintro ⟨v,(e|p),hw,rfl⟩
    · change 0 < value (x ∘ oldF.edgeWidth (old.edge e.val)) ∧ _
      refine ⟨(oldData.edge e.val).symm ▸ hw,?_⟩
      by_cases h : N.src e.val=v
      · exact Or.inl (decide_eq_true h)
      · refine Or.inr (fun eqn => h ?_)
        change value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) true)) =
          value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) false)) at eqn
        have same := (oldData.src e.val).symm.trans (eqn.trans (oldData.dst e.val))
        exact (old.site.injective (oldF.sites.injective (Fin.ext same))).trans (e.property.resolve_left h)
    · change 0 < value (x ∘ oldF.portWidth (portID p.val))
      exact hw.trans_eq (oldData.port p.val).symm

variable (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
omit [Fintype P] in
include live in
/-- Every occupied new equality site produces its single relay command, with no
row at an unused position of a short or entirely absent stripe. -/
theorem relay_enabled_iff (i : Fin s.edges) (j : Fin extra) :
    (input).eval x (.inr (i,j),.inl ()) = true ↔
      ∃ e, old.edge e = i ∧ j.val < route.interior e := by
  rw [inputs,Frame.subst_eval,source_enable]
  simp only [tableFields,table,Frame.withInput_eval_inl,Sum.elim_inr]
  exact (live (hop i j.succ)).trans (relay_live_iff old route fit i j)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- The finite source filter on a retained site gives the old endpoints in precisely
the stable sparse ID order used by its intrinsic copy program. -/
theorem selected_old (v : N.Site) (keep : Row s.edges np extra → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, 0 < width N v r ∧ .inl (nameOld old portID v r) = t) :
    selected keep = (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) := by
  let xs := (List.finRange ((s.edges*2+np)+s.edges*extra)).filter fun i => keep (ordinal.symm i)
  let ns := fun r : Placement.Row N v => (Sum.inl (nameOld old portID v r) : Row s.edges np extra)
  let f := ordinal ∘ ns
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := fun _ _ h =>
    (nameOld old portID v).injective (Sum.inl.inj (ordinal.injective h))
  have mem (i) : i ∈ xs ↔ i ∈ (oldRows old portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,oldRows,decide_eq_true_eq,all,true_and]
    constructor
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,((ordinal.symm_apply_apply (ns r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((dup.filter _).map inject)).mpr mem
  have first : (List.finRange ((s.edges*2+np)+s.edges*extra)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin ((s.edges*2+np)+s.edges*extra) → _)).sortedLE_ofFn.pairwise
  have last : ((oldRows old portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing old portID v a b h).le) (order.filter _)
  have he : xs = (oldRows old portID v).map f := perm.eq_of_pairwise' (first.filter _) last
  change xs.map ordinal.symm = _
  rw [he,List.map_map]
  simp only [f,ns,Function.comp_def,Equiv.symm_apply_apply]

/-- A relay's unique marked candidate occupies one row independently of its two hop widths. -/
theorem selected_relay {m : ℕ} (keep : Row m np extra → Bool) (r : Row m np extra)
    (correct : ∀ t, keep t = true ↔ t = r) : selected keep = [r] := by
  let xs := (List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)
  have mem (i) : i ∈ xs ↔ i ∈ [ordinal r] := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_singleton]
    exact ordinal.symm_apply_eq
  have eqn := List.perm_singleton.mp
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)).mpr mem)
  change xs.map ordinal.symm = _
  change xs = [ordinal r] at eqn
  rw [eqn]
  simp

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGatePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 (prettyPrint := false) "st" => (table oldF newF work extent).eval x
local notation3 (prettyPrint := false) "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

omit [Fintype σ] in
private theorem ptr {S M n V a t u : ℕ} {T : Type*} {pbits : T → ℕ} (A : Network D T pbits)
    (f : CellAddressCircuit.Fields S M n V a t u σ) (sites : A.Site ↪ Fin S) (edges : A.Edge ↪ Fin M)
    (ports : T ↪ Fin n) (data : Views.EndpointData A f sites edges ports x) (v : A.Site) (z : Incident A v) :
    value (x ∘ f.ptr (Layer.edgeEnd (edges z.val) (decide (A.src z.val=v)))) = (f.sites (sites v)).val := by
  by_cases hs : A.src z.val=v
  · simpa [Layer.edgeEnd,hs] using data.src z.val
  · simpa [Layer.edgeEnd,hs,z.property.resolve_left hs] using data.dst z.val

omit [Fintype P] in
include live shape in
private theorem target (v : N.Site) (e : Incident N v) :
    oldTarget (nameOld old portID v (.inl e)) (long F st (nameOld old portID v (.inl e))) =
      Layer.edgeEnd ((rows).edge (endpoint N route v e).val) (decide ((G).src (endpoint N route v e).val = .inl v)) := by
  apply old_target_eq old route fit v e _ (shape e.val)
  change st (.inl (present (hop (old.edge e.val) (Fin.last extra)))) = true ↔ _
  simpa only [table,Frame.withInput_eval_inl] using live (hop (old.edge e.val) (Fin.last extra))

omit [Fintype P] [Fintype σ] in
include oldData in
private theorem old_ptr (v : N.Site) (r : Placement.Row N v) :
    value (x ∘ oldF.ptr (oldEnd (nameOld old portID v r))) = (oldF.sites (old.site v)).val := by
  cases r with
  | inl e => exact ptr N oldF old.site old.edge portID oldData v e
  | inr p => exact (oldData.attach p.val).trans (congrArg (fun u => (oldF.sites (old.site u)).val) p.property)

private theorem oldViewRead (a : CellAddressCircuit.End s.edges np) :
    value (st ∘ (F).oldView a) = value (fun j => (Views.frame oldF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inl]

private theorem newViewRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newView a) = value (fun j => (Views.frame newF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,parallelFrame_eval_inl]

private theorem newPtrRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newPtr a) = value (x ∘ newF.ptr a) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl]

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include oldData in
private theorem widthRead (v : N.Site) (r : Placement.Row N v) :
    value (st ∘ widthPins F (nameOld old portID v r)) = Placement.width N v r := by
  cases r with
  | inl e =>
    change value (st ∘ (F).edgeWidth (old.edge e.val)) = N.width e.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.edge e.val
  | inr p =>
    change value (st ∘ (F).portWidth (portID p.val)) = bits p.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.port p.val

set_option maxHeartbeats 1800000 in
include oldData newData oldFit newFit live shape hw he in
/-- The circuit's retained command is exactly the original site's sparse copy,
with the true work prefixes and chosen endpoint starts in its immutable local bank. -/
theorem old_command (v : N.Site) (r : Placement.Row N v) :
    Layer.command (values F st (.inl (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).record (prior v) := by
  let u := oldEnd (nameOld old portID v r)
  have addr := old_ptr old portID oldF oldData v r
  have workAt := (Layer.prefix_value oldF work x (old.site v) u addr).trans (hw v)
  have extentAt := (Layer.prefix_value oldF extent x (old.site v) u addr).trans (he v)
  have sizes : values F st (.inl (nameOld old portID v r)) .work = (prior v).work ∧
      values F st (.inl (nameOld old portID v r)) .extent = (prior v).size := by
    simpa only [values,tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,
      parallelFrame_eval_inl,u] using And.intro workAt extentAt
  have oldAt : value (st ∘ (F).oldView (oldEnd (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).oldStart := by
    rw [oldViewRead]
    cases r with
    | inl e => exact Views.incident_value N oldF old.site old.edge portID oldData oldFit v e
    | inr p => exact Views.attached_value N oldF old.site old.edge portID oldData oldFit v p
  have newAt : value (st ∘ (F).newView (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) =
      (slice N route v old.edge (rows).edge portID r).newStart := by
    rw [newViewRead]
    cases r with
    | inl e =>
      rw [target old route fit portID oldF newF work extent present live shape v e]
      exact Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (endpoint N route v e)
    | inr p => exact Views.attached_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (attached N route v p)
  rw [Layer.command,sizes.1,sizes.2]
  simp only [values,add_zero,widthRead old portID oldF newF work extent present oldData,
    oldAt,newAt,Slice.record]
  rfl

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include newData live shape in
/-- The owner of a retained command is the new directory code of its true retained site. -/
theorem old_owner (v : N.Site) (r : Placement.Row N v) :
    owner F st (.inl (nameOld old portID v r)) = (newF.sites ((rows).site (.inl v))).val := by
  change value (st ∘ (F).newPtr (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) = _
  rw [newPtrRead]
  cases r with
  | inl z =>
    rw [target old route fit portID oldF newF work extent present live shape v z]
    exact ptr G newF (rows).site (rows).edge portID newData (.inl v) (endpoint N route v z)
  | inr p =>
    exact (newData.attach p.val).trans (congrArg (fun a => (newF.sites ((rows).site (.inl a))).val) p.property)

variable (j : (e : N.Edge) × Fin (route.interior e))
local notation3 (prettyPrint := false) "slot" => (Sum.inr (old.edge j.1,j.2.castLE (fit j.1)) : Row s.edges np extra)
omit [Fintype P] in
include newData in
/-- A relay is owned by the destination of its physical predecessor hop. -/
theorem relay_owner : owner F st slot = (newF.sites ((rows).site (.inr j))).val := by
  have ht := relay_left_eq (np := np) old route fit j
  simp only [owner,Sum.elim_inr,ht,tableFields,table,Function.comp_def,Frame.withInput_eval_inl]
  exact ptr G newF (rows).site (rows).edge portID newData (.inr j) (leftHop N route j)

include oldData newData newFit in
/-- Both strided port fields of the emitted relay row are the adjacent hop views.
Its one-copy program has no private prefix and no opaque factor. -/
theorem relay_command : Layer.command (values F st slot) = relayRecord N route (rows).edge portID j := by
  have hl := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (leftHop N route j)
  have hr := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (rightHop N route j)
  have wl : value (st ∘ (F).edgeWidth (old.edge j.1)) = N.width j.1 := by
    simpa only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl] using oldData.edge j.1
  have left : value (st ∘ (F).newView (relayLeft (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (leftHop N route j) := by
    rw [newViewRead,relay_left_eq (np := np) old route fit j]; exact hl
  have right : value (st ∘ (F).newView (relayRight (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (rightHop N route j) := by
    rw [newViewRead,relay_right_eq (np := np) old route fit j]; exact hr
  simp only [Layer.command,values,add_zero,zero_add,wl,left,right]
  rfl

include oldData newData oldFit newFit live shape hw he in
/-- Every encoded address at an original site fits its declared word as soon as
the whole installed slab does. No additional per-record range premise is needed. -/
theorem old_room (v : N.Site) (r : Placement.Row N v) (size : (prior v).incoming = incoming N v)
    (fits : (prior v).size + incoming G (.inl v) < 2^w) :
    let arg := values F st (.inl (nameOld old portID v r))
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := old_command old route fit portID oldF newF work extent present prior
    oldData newData oldFit newFit live shape hw he v r
  let sl := slice N route v old.edge (rows).edge portID r
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      ((prior v).work+sl.oldStart,(prior v).size+sl.newStart) := congrArg starts cmd
  have lim := OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.limits N route v old.edge (rows).edge portID r
  have l : sl.oldStart ≤ (prior v).incoming := size.symm ▸ ((Nat.le_add_right ..).trans lim.1)
  have rr : sl.newStart ≤ incoming G (.inl v) := (Nat.le_add_right ..).trans lim.2
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.add_le_add_left l _).trans (Nat.le_add_right (prior v).size _)).trans_lt fits),
    (congrArg Prod.snd bases).trans_lt ((Nat.add_le_add_left rr _).trans_lt fits)⟩

include oldData newData newFit in
/-- At a relay both published addresses lie inside its actual incidence array. -/
theorem relay_room :
    let arg := values F st slot
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := relay_command old route fit portID oldF newF work extent present oldData newData newFit j
  have l := wireEnd_le G (rows).edge portID (.inr j) (leftHop N route j)
  have r := wireEnd_le G (rows).edge portID (.inr j) (rightHop N route j)
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      (wireStart G (rows).edge portID (.inr j) (leftHop N route j),
       wireStart G (rows).edge portID (.inr j) (rightHop N route j)) := congrArg starts cmd
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.le_add_right ..).trans l).trans_lt (newFit _)),
    (congrArg Prod.snd bases).trans_lt (((Nat.le_add_right ..).trans r).trans_lt (newFit _))⟩

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateOwners
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site (old.subdivide route extra fit).edge portID x)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
local notation3 (prettyPrint := false) "ins" => inputs oldF newF work extent present

include oldData live in
/-- Every enabled source names an actual command at an actual site of the chosen
subdivision, and every such command is enabled. -/
theorem active_iff (t : Row s.edges np extra) :
    (ins).eval x (t,.inl ()) = true ↔ ∃ v, Candidate old route fit portID v t := by
  rcases t with a | ⟨i,j⟩
  · rw [old_enabled_iff old portID oldF newF work extent present oldData]
    constructor
    · rintro ⟨v,r,hw,h⟩
      exact ⟨.inl v,r,hw,congrArg Sum.inl h⟩
    · rintro ⟨v | j,h⟩
      · obtain ⟨r,hw,he⟩ := h
        exact ⟨v,r,hw,Sum.inl.inj he⟩
      · cases h
  · rw [relay_enabled_iff old oldF newF work extent present route fit live]
    constructor
    · rintro ⟨e,rfl,hi⟩
      exact ⟨.inr ⟨e,⟨j.val,hi⟩⟩,rfl⟩
    · rintro ⟨v | u,h⟩
      · obtain ⟨_,_,he⟩ := h
        cases he
      · obtain ⟨e,ui⟩ := u
        change Sum.inr (i,j) = Sum.inr (old.edge e,ui.castLE (fit e)) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
        exact ⟨e,rfl,ui.isLt⟩

omit [Fintype P] in
include newData live shape in
/-- Every eligible command carries its unique actual successor site's sparse code. -/
theorem candidate_owner (v : (G).Site) (t : Row s.edges np extra) (h : Candidate old route fit portID v t) :
    value (fun j => (ins).eval x (t,.inr (.inl j))) = (newF.sites ((rows).site v)).val := by
  simp only [inputs,Frame.subst_eval,source_owner]
  cases v with
  | inl a =>
    obtain ⟨r,_,rfl⟩ := h
    exact old_owner old route fit portID oldF newF work extent present newData live shape a r
  | inr j =>
    change t = nameRelay (np:=np) old route fit j at h
    rw [h]
    exact relay_owner old route fit portID oldF newF work extent present newData j

include oldData newData live shape in
/-- The enable bit and actual owner word select exactly the named commands at a site. -/
theorem selectedAt_iff (v : (G).Site) (t : Row s.edges np extra) :
    selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site v)).val t = true ↔
      Candidate old route fit portID v t := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq]
  have gate := active_iff old route fit portID oldF newF work extent present oldData live t
  have own := candidate_owner old route fit portID oldF newF work extent present newData live shape
  constructor
  · rintro ⟨alive,key⟩
    obtain ⟨v',hc⟩ := gate.mp alive
    obtain rfl := (rows).site.injective (newF.sites.injective (Fin.ext ((own v' t hc).symm.trans key)))
    exact hc
  · intro hc
    exact ⟨gate.mpr ⟨v,hc⟩,own v t hc⟩

include oldData newData live shape in
/-- Stable filtering for each retained original site gives exactly its positive-width
endpoint and port copy rows, in its own canonical original table order. -/
theorem selectedAt_oldRows (v : N.Site) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inl v))).val) =
      (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) :=
  selected_old old portID v _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inl v))

include oldData newData live shape in
/-- A relay receives exactly its own one physical command, even when the original
edge has zero width. -/
theorem selectedAt_relayRows (j : (e : N.Edge) × Fin (route.interior e)) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inr j))).val) =
      [nameRelay old route fit j] :=
  selected_relay _ _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inr j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

local notation3 (prettyPrint := false) "out" => frozen oldF newF work extent present

/-- The actual stored candidate flag is the same gate used to eliminate duplicate loops and holes. -/
theorem frozen_enable (t : Row s.edges np extra) : (out).eval x (t,.inl ()) =
    (inputs oldF newF work extent present).eval x (t,.inl ()) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.1 x t

/-- The complete owner word returned by the emitted program is the true successor-site pointer. -/
theorem frozen_owner (t : Row s.edges np extra) (j : Fin d') : (out).eval x (t,.inr (.inl j)) =
    (inputs oldF newF work extent present).eval x (t,.inr (.inl j)) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.1 x t j

include oldData newData oldFit newFit live shape hw he in
/-- Stable extraction for a retained site yields its actual endpoint-copy block, with
the original program's work prefix and the successor's site-local addresses. -/
theorem frozen_old (v : N.Site) (size : (prior v).incoming = incoming N v)
    (room : (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inl v))).val =
      (cuts N route v old.edge (rows).edge portID).map (fun z => marked (z.record (prior v))) := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_oldRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [oldRows,cuts,List.map_map]
  apply List.map_congr_left
  intro r _
  have fit' := old_room old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r size room
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (.inl (nameOld old portID v r)) one fit'.1 fit'.2
  have eqn := old_command old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
    live shape hw he v r
  exact h.trans (congrArg marked eqn)

include oldData newData newFit live shape in
/-- A genuine inserted relay yields its single intrinsic predecessor/successor equality,
including its two concrete wire addresses, for the stored scalar rectangle. -/
theorem frozen_relay (j : (e : N.Edge) × Fin (route.interior e)) (one : 1 < 2^w) :
    atSite (out) x (newF.sites ((rows).site (.inr j))).val =
      [marked (relayRecord N route (rows).edge portID j)] := by
  simp only [atSite,frozen_enable,frozen_owner]
  change (selected (selectedAt oldF newF work extent present (x:=x) _)).map _ = _
  rw [selectedAt_relayRows old route fit portID oldF newF work extent present oldData newData live shape]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  have fit' := relay_room old route fit portID oldF newF work extent present oldData newData newFit j
  have h := (Classical.choose_spec (emit_subdivision oldF newF work extent present)).2.2.2 x
    (nameRelay old route fit j) one fit'.1 fit'.2
  exact h.trans (congrArg marked (relay_command old route fit portID oldF newF work extent present
    oldData newData newFit j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

open FrozenTape

include oldData newData oldFit newFit live shape hw he in
/-- The emitted subdivision block owns no spurious rows, and each site's frozen
record list is exactly the list actually installed at that site by the subdivided
private programs, including empty original lists and the single record at each relay. -/
theorem tapeBlock (size : ∀ v, (prior v).incoming = incoming N v)
    (room : ∀ v, (prior v).size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (tapeSchema s.edges np extra w).Block ((tapeFrame oldF newF work extent present).eval x)
      (fun v => (newF.sites ((rows).site v)).val)
      (fun v => (addedRecords old route fit portID prior v).map marked) := by
  let f := frozen oldF newF work extent present
  constructor
  · intro t _ alive
    simp only [tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_enable] at alive
    obtain ⟨v,cv⟩ := (active_iff old route fit portID oldF newF work extent present oldData live t).mp alive
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,tapeFrame,NineWords.adapt,Frame.select_eval,NineWords.pin,frozen_owner]
    exact candidate_owner old route fit portID oldF newF work extent present newData live shape v t cv
  · intro v
    rw [tapeSchema,tapeFrame,NineWords.atSite,List.filter_map]
    change atSite f x (newF.sites ((rows).site v)).val = _
    cases v with
    | inl a =>
      simp only [addedRecords,List.map_map,Function.comp_def]
      exact frozen_old old route fit portID oldF newF work extent present prior oldData newData oldFit newFit
        live shape hw he a (size a) (room a) one
    | inr j =>
      exact frozen_relay old route fit portID oldF newF work extent present oldData newData newFit live shape j one

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}

variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

omit [Fintype P] in
/-- The previous complete image, transported to the successor codes, occupies exactly
the old sites. No inserted relay receives an inherited record from this transport. -/
theorem carrySection (prior : N.Site → Site)
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding) prior) :
    S.Section (((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (Sum.elim (fun v => (prior v).rows) (fun _ => [])) := by
  let f := FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)
  have original : S.Block (previous.eval x) (fun v => (oldF.sites (old.site v)).val)
      (fun v => (prior v).rows.map marked) := before.toSection _
  have translated := original.rekey S oldF.sites (retainedCodes newF)
  have codeEq (v : N.Site) : (retainedCodes newF (old.site v)).val = (newF.sites ((rows).site (.inl v))).val := rfl
  have ev : (f.subst previous).eval x = f.eval (previous.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((f.subst previous).eval x) _ _
  rw [ev]
  constructor
  · intro r hr en
    obtain ⟨v,kv⟩ := translated.owners r hr en
    exact ⟨.inl v,kv.trans (codeEq v)⟩
  · rintro (v | j)
    · exact translated.atSite v
    · apply translated.fresh S
      intro v eqn
      have h := ((rows).site.injective (newF.sites.injective (Fin.ext ((codeEq v).symm.trans eqn))))
      cases h

include oldData newData oldFit newFit live shape hw he in
/-- One fixed tape circuit exports the entire chronological, canonically marked
private row list for every site of the true subdivided network. -/
theorem completeTape_image
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding)
      (fun v => (prior v).program))
    (room : ∀ v, (prior v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (S.append (tapeSchema s.edges np extra w)).Image
      ((completeTape oldF newF work extent present previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route old.edge (rows).edge portID prior v).program) := by
  let previousRows := Sum.elim (fun v => (prior v).program.rows) (fun _ : (e : N.Edge) × Fin (route.interior e) => [])
  let id := (((rows).site.trans newF.sites).trans Fin.valEmbedding)
  let stages := fun v => (prior v).program
  let fresh := addedRecords old route fit portID stages
  let rekeyed := (FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous
  have oldSection : S.Section (rekeyed.eval x) id previousRows :=
    carrySection old route fit oldF newF S previous stages before
  have newSection : (tapeSchema s.edges np extra w).Section ((tapeFrame oldF newF work extent present).eval x) id fresh :=
    tapeBlock old route fit portID oldF newF work extent present stages oldData newData oldFit newFit live shape hw he
      (fun v => (prior v).size) room one
  have h := appendFrame_section S (tapeSchema s.edges np extra w) rekeyed (tapeFrame oldF newF work extent present)
    x id previousRows fresh oldSection newSection
  apply h.image _ _
  rintro (v | j)
  · exact (Site.retain_rows (stages v) _ _).symm
  · rfl

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]

local notation3 (prettyPrint := false) "geo" => SavedPins B V E w

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

/-- The geometric assignment of each child in the augmented pre-frame. -/
theorem batch_geo (i : Fin k) (j : geo) : (batch extra hv p fit g).eval x' (i,.inl j) =
    g.eval (fun z => x' (z.1,.inl z.2)) (i,j) := by
  have eq : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  simp [batch,shapePass,Frame.subst_eval,eq]

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]

variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

local notation3 (prettyPrint := false) "Out" => T.append (Format.subdivision s.edges np extra w)

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

variable (x : Fin k × T.Output Old s.sites w w → Bool)

/-- Each frozen record bit is read from this very child's previous tape and new endpoint computation. -/
theorem batch_tape (i : Fin k) (j : Pins (Out).Rows (Out).Payload w) :
    (batch T prior ports fit pre).eval x (i,.inr j) =
      (leaf (B := B) T prior ports fit i).eval ((joint T pre).eval x) j := by
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,copies]
  exact (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.2 _ i j

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w

local notation3 (prettyPrint := false) "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)
    (pre : Frame (Fin k × WithWidths Old s.sites w)
      (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))
    (x : Fin k × T.Output Old s.sites w w → Bool) (i : Fin k)

local notation3 (prettyPrint := false) "raw" => fun z : Fin k × WithWidths Old s.sites w => x (z.1,.inl z.2)
local notation3 (prettyPrint := false) "y" => pre.eval raw
local notation3 (prettyPrint := false) "joined" => (joint T pre).eval x

private theorem joint_eval : joined = (constants _).eval (Sum.elim x y) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x = raw :=
    funext (Frame.initial_eval _ _)
  funext z
  cases z with
  | inr b => simp [joint,constants_eval]
  | inl a =>
    cases a with
    | inl u => simp [joint,constants_eval]
    | inr v => simp [joint,constants_eval,sel]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (route : N.WireRoutes)
    (rows : Rows s N) (bound : ∀ e, route.interior e ≤ extra)
    (portID : P ↪ Fin np) (oldDummy : Fin s.edges → N.Site) (newDummy : Fin (s.subdivide extra).edges → (N.subdivide route).Site)
    (programs : Site.Programs N)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "next" => rows.subdivide route extra bound
local notation3 (prettyPrint := false) "F0" => oldFields (B := B) T prior ports fit i
local notation3 (prettyPrint := false) "F1" => newFields (B := B) (Old := Old) T ports fit i
local notation3 (prettyPrint := false) "wordPin" => siteWord (B := B) (Old := Old) (extra := extra) T i
local notation3 (prettyPrint := false) "hopPin" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
local notation3 (prettyPrint := false) "priorTape" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i

/-- The full shared pre-frame on a genuine subdivision. The inputs here are the old and
returned public endpoint directories, both physical width words, and the previously frozen
tape. The original programs and all relay equalities have their actual new sparse owner IDs. -/
theorem batch_image
    (oldReady : Represents N rows.site rows.edge oldDummy (fun z => x (i,.inl (.inl (prior z)))))
    (newReady : Represents G (next).site (next).edge newDummy (fun z => y (i,.inl (.inr (.inr z)))))
    (live : ∀ j, y (i,.inl (.inl j)) = true ↔ j ∈ Set.range (next).edge)
    (portsOK : ports.Reads N rows.site portID) (widthFit : ∀ j, ports.width j < 2^w)
    (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
    (words : ∀ v b, value (fun j => x (i,.inl (.inr (rows.site v,b,j)))) =
      if b then (programs v).program.size else (programs v).program.work)
    (before : T.schema.Image (fun z => x (i,.inr z)) (rows.site.trans Fin.valEmbedding) (fun v => (programs v).program))
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming G v < 2^w)
    (room : ∀ v, (programs v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (T.append (Format.subdivision s.edges np extra w)).schema.Image
      (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) ((next).site.trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route rows.edge (next).edge portID programs v).program) := by
  let full := Sum.elim x y
  have join := joint_eval T pre x
  have oldData : Views.EndpointData N F0 rows.site rows.edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints ((Nat.le_add_right s.sites _).trans fit)
      (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.PrepBatch.oldRead (extra := extra) (B := B) T prior i) ports.host ports.width N rows.site rows.edge oldDummy portID
      full oldReady portsOK.attach portsOK.size widthFit portsOK.hole
  have newData : Views.EndpointData G F1 (next).site (next).edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints fit (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.PrepBatch.newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i)
      ports.host ports.width G (next).site (next).edge newDummy portID full newReady
      (fun p => (portsOK.attach p).trans ((rows.subdivide_old route extra bound _).symm)) portsOK.size widthFit portsOK.hole
  have hp (j) : joined (hopPin j) = true ↔ j ∈ Set.range (next).edge := by
    simpa only [join,hopPresent,constants_eval,Sum.elim_inl,Sum.elim_inr] using live j
  have oldBits (b : Bool) (v : N.Site) : value (joined ∘ wordPin b (rows.site v)) =
      if b then (programs v).program.size else (programs v).program.work := by
    simpa only [join,siteWord,constants_eval,Sum.elim_inl,Function.comp_def] using words v b
  have prev : (priorTape).eval joined = fun j => x (i,.inr j) := by
    funext j
    simp only [join,earlier,Frame.initial_eval,constants_eval,Sum.elim_inl]
  have priorImage : T.schema.Image ((priorTape).eval joined)
      ((rows.site.trans (F0).sites).trans Fin.valEmbedding) (fun v => (programs v).program) := by
    rw [prev]; exact before
  have h := Gates.completeTape_image rows route bound portID F0 F1 (wordPin false) (wordPin true) hopPin programs
    oldData newData oldFit newFit hp shape (fun v => oldBits false v) (fun v => oldBits true v)
    T.schema priorTape priorImage room one
  have output : (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) =
      (leaf (B := B) T prior ports fit i).eval joined := funext (batch_tape T prior ports fit pre x i)
  rw [output]; exact h

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

private theorem tape_at_names {D d j V E np w : ℕ} {P K R B : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : tape.Image x ((row.siteRoutes r δ).site.trans Fin.valEmbedding)
      (fun v => (@Subdivision.subdividePrivatePrograms D _ _ np P fin bits p.layout
        (r.routes δ) row.edge (row.siteRoutes r δ).edge port old v).program)) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    tape.Image x (dir.sites.trans Fin.valEmbedding) (fun v => (actual v).program) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact rawImage

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The raw child image compiled from its true route is precisely the full private tape of
the named installed child passed to the next node. Both the physical keys and the rows are
transported through the compilation's stored equalities. -/
theorem installedTape_image (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {R B : Type} (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : let p := (c i).val.pack
      let r := routes deep ht c i
      let row := (c i).val.rows
      let new := row.siteRoutes r S.radius
      tape.Image x (new.site.trans Fin.valEmbedding)
        (fun v => (Subdivision.subdividePrivatePrograms p.layout (r.routes S.radius) row.edge new.edge
          (rows.ports 0) (old i) v).program)) :
    tape.Image x (((A.epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact tape_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) tape x rawImage

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedPreRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem endpoints_at_names {D l d V E w : ℕ} {P K B : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) l) (p' : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p V E) (dir' : Directory p' V E) (level : l = d) (hp : HEq p p') (hd : HEq dir dir')
    (y : WorkWords.SavedPins B V E w → Bool)
    (ready : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun z => y (.inr (.inr z))))
    (live : ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir.cables) :
    PublicEndpoints.Represents p'.pack.layout dir'.sites dir'.cables dir'.dummy (fun z => y (.inr (.inr z))) ∧
      ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir'.cables := by
  subst d
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  exact ⟨ready,live⟩

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
    (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 (prettyPrint := false) "comp" => C.atLevel t ht
local notation3 (prettyPrint := false) "W" => (comp).widthPre rfl ports fit
local notation3 (prettyPrint := false) "input" => fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
local notation3 (prettyPrint := false) "shape₀" => boundaryShape S start t
local notation3 (prettyPrint := false) "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 (prettyPrint := false) "outFmt" => ProgramSchemas.stage S start w base t 0
local notation3 (prettyPrint := false) "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

/-- The checked subdividing gate output contains exactly the raw route's occupied hops
and its true new endpoint rows. This identifies the actual leaf with its public source
before the private-program transport at that same leaf. -/
theorem pre_names (geometry : ∀ i, (fun j => x (i,.inl (.inl j))) = (c i).val.words) (i : Fin (fan S)) :
    let p := (c i).val.pack
    let route := routes deep ht c i
    let names := (c i).val.rows.siteRoutes route S.radius
    let y := fun z => (W).eval input (i,.inl z)
    PublicEndpoints.Represents (route.subdivided S.radius).layout names.site names.edge
      (RouteRows.stripeDummy p route (c i).val.rows (c i).val.dummy) (fun z => y (.inr (.inr z))) ∧
      ∀ j, y (.inl j) = true ↔ j ∈ Set.range names.edge := by
  intro p route names y
  let a := (comp).input c
  let z := (a.flat i).val
  have childEq : (fun j : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
      x (j.1,.inl (.inl j.2))) = childWords c := funext fun j => congrFun (geometry j.1) j.2
  have same : y = z.words := by
    funext j
    have hj := (comp).widthPre_geo rfl ports fit (fun u v => x (u,.inl v)) i j
    exact hj.trans ((congrArg (fun f => (comp).pre.eval f (i,j)) childEq).trans (congrFun (a.initialWords i) j))
  let original := RouteRows.initialDirectory p route (c i).val.rows (c i).val.dummy S.radius_pos
  have loc := RouteRows.actual_initial S.radius_pos z.placed (a.initialSites i) p route
    (S.start_level (offset S start t)) (a.originalPack i) (a.originalRoutes i)
  have chk := endpoints_at_names z.placed (route.initialPlacedPack S.radius_pos) z.names original
    (S.start_level (offset S start t)) loc (a.names i) z.words
    (a.flat i).property.reads.geometry.names (a.flat i).property.reads.present
  rw [same]; exact chk

variable (port : Port (fan S) P t ↪ Fin (portSlots S start t 0))
    (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
local notation3 (prettyPrint := false) "privateRows" => (comp).program.privateSiteRows port seedNum

/-- Every real named child at the first inner stage receives the complete executable
row sequence of its genuine installed program, with no geometry-specific tape input. -/
theorem tapePre_image (i : Fin (fan S))
    (geometry : ∀ j, (fun z => x (j,.inl (.inl z))) = (c j).val.words)
    (widths : ∀ v b, value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work)
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : ports.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (widthFit : ∀ j, ports.width j < 2^w) (one : 1 < 2^w)
    (oldFit : ∀ v, incoming (c i).val.pack.layout v < 2^w)
    (newFit : ∀ z, incoming ((routes deep ht c i).subdivided S.radius).layout z < 2^w)
    (room : ∀ v, (old i v).program.size + incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w) :
    (outFmt).schema.Image (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms privateRows c old i v).program) := by
  let row := (c i).val.rows
  let rt := routes deep ht c i
  let p := (c i).val.pack
  let next := row.siteRoutes rt S.radius
  let raw := priorEndpoints (S := S) (start := start) (w := w) t
  have original : PublicEndpoints.Represents p.layout row.site row.edge (c i).val.dummy
      (fun z => x (i,.inl (.inl (raw z)))) := by
    have read : (fun z => x (i,.inl (.inl (raw z)))) =
        (fun z => (c i).val.words (.inr (.inr z))) := funext fun z => congrFun (geometry i) (raw z)
    rw [read]
    exact (c i).property.ready.names
  obtain ⟨endpoints,alive⟩ := pre_names C base t ht ports fit c x geometry i
  have img := PrepBatch.batch_image (B := leafB) (extra := interiors S) (s := shape₀) Fmt raw ports fit W x i
    p.layout (rt.routes S.radius) row (Rows.route_interior_le rt S.radius) port (c i).val.dummy
    (RouteRows.stripeDummy p rt row (c i).val.dummy) (old i)
    original endpoints alive portOK widthFit (Subdivision.Gates.siteRoutes_length rt S.radius) widths previous oldFit newFit room one
  exact (comp).installedTape_image privateRows c old i rfl (outFmt).schema
    (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z)) img

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapePre_image := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapePre_image
