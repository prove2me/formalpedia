-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:19:12.384805+00:00
-- url     : https://prove2.me/submissions/08df8673-51ea-4b71-83c7-49908fd3d6cd

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

theorem avoid_store (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> simp [Avoid, Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell]

theorem avoid_not_mem {c : Char} {s : String} (h : Avoid c s) : c ∉ s.toList := h

attribute [local irreducible] Avoid

theorem tdn_base_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) :
    Avoid '~' (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Core.stateName,
      Tile.Construction.Passes.Tdn.Core.passName, Tile.Construction.Passes.Tdn.Core.parityName,
      Tile.Construction.Passes.Tdn.Core.bitName, Tile.Construction.Passes.Tdn.Core.guideIn,
      Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Core.keyName,
      Tile.Construction.Passes.Tdn.Station.localLab,
          Tile.Construction.Passes.Tdn.Station.transitionLab,
      Tile.Construction.Passes.Tdn.Station.transitionFields,
          Tile.Construction.Passes.Tdn.Station.bridgeLab,
      Tile.Construction.Passes.Tdn.Station.sa, Tile.Construction.Passes.Tdn.Station.baseLab,
      Tile.Construction.Passes.Tdn.Station.rawLab]
  all_goals
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))

theorem tdn_station_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (l : LL) :
    Avoid '~' (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l
  case shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat' first | assumption | ((
                                     first
                                         | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                         | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                         | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                         | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN]
    exact tdn_base_avoids j p b _

theorem tdn_launch_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Avoid '~' (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
      Tile.Construction.Passes.Tdn.Core.parityName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))
  · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.parityName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))

theorem tdn_route_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (l : LR) :
    Avoid '~' (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l
  case shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat' first | assumption | ((
                                     first
                                         | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                         | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                         | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                         | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))
  case launch => exact tdn_launch_avoids j p
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.keyName,
      Tile.Construction.Passes.Tdn.Core.parityName]
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))

/-- The entire original TDN relation has no mode suffix, including its real
pass12 Q6SER.HEAD launch and the original shear labels. -/
theorem tdn_no_tilde_proof {L : String} {d : Direction 3} (h : RecvTdn L d) :
    '~' ∉ L.toList := by
  apply avoid_not_mem
  rcases h with ⟨gamma,hg,rfl,rfl⟩ | ⟨j,p,en,hen,rfl,rfl⟩
  · cases gamma with
    | rdr j p l => exact tdn_station_avoids j p false l
    | prv j p b l => exact tdn_station_avoids j p b l
  · exact tdn_route_avoids j p _

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.CrossOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab) in
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy) in
open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm) in
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
theorem solution :
    ∀ {L : String} {d : Direction 3} (h : RecvTdn L d),
    '~' ∉ L.toList :=
  @Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde_proof
end
