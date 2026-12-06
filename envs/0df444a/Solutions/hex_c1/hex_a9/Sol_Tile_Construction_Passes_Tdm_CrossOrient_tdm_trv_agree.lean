-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:47:22.070958+00:00
-- url     : https://prove2.me/submissions/1944441f-46dc-4266-a631-cb3673b794d8

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
import Theorems.hex_76.hex_92.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_recvTdm_functional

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

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Travel.TrvLabelDir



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

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm recvTdm_functional)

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

theorem avoid_not_mem {c : Char} {s : String} (h : Avoid c s) : c ∉ s.toList := h

attribute [local irreducible] Avoid

/-- The actual TRAVEL launch into TDM is received by the original first LU. -/
theorem trv_tdm_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.tdmLaunch p mu) zm := by
  refine Or.inl ⟨0,Tile.Construction.Travel.TrvRoute.tdmMode mu,
    .rdr 0 (Tile.Construction.Travel.TrvRoute.boolParity p) (.lo false 3),rfl,?_,rfl⟩
  rfl

/-- The actual TRAVEL DELAY launch is also the final TDM gate's launch.
The reference LU supplies its direction, not physical TDM stock membership. -/
theorem trv_delay_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.delayLaunch p mu) zm := by
  refine Or.inr ⟨2,Tile.Construction.Travel.TrvRoute.tdmMode mu,
      Tile.Construction.Travel.TrvRoute.boolParity p.flip,
    Tile.Construction.Passes.Tdn.RouteJ.luE,Tile.Construction.Passes.Tdn.RouteJ.luE_mem,?_,rfl⟩
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch 2
      (Tile.Construction.Travel.TrvRoute.tdmMode mu)
      (Tile.Construction.Travel.TrvRoute.boolParity p.flip) = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg (by decide : ¬ (2 : Tile.Construction.Passes.Tdm.Core.Pass).val < 2)]
  cases p <;> cases mu <;> rfl

theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

theorem trv_name_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvControl.sourceStateName s) := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q n =>
    dsimp only [Tile.Construction.Travel.TrvControl.renderStateName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))
  | header mu => cases mu <;> simp [Tile.Construction.Travel.TrvControl.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ Tile.Construction.Travel.TrvKey.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [Tile.Construction.Travel.TrvControl.renderStateName,
        Tile.Construction.Travel.TrvControl.renderFinalKey, Avoid]

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_bit_avoids (b : Bool) : Avoid '~'
    (Tile.Construction.Travel.TrvSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell, Avoid]

theorem trv_store_avoids (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Travel.TrvSpelling.storeEdgeSpell, Avoid]

theorem trv_scoped_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

theorem trv_tuple_avoids (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                        | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                        | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))

theorem trv_reset_token_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases Tile.Construction.Travel.TrvControl.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

theorem trv_north_avoids (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply trv_north_base_avoids
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_guide_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                     first
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                               first
                                                                                                                   | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                                                   | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                                                                                                   | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                                                                                                   | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_station_avoids (gamma : Tile.Construction.Travel.J.GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true) :
        Avoid '~' (Tile.Construction.Travel.J.spellG gamma) := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

theorem trv_route_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) : Avoid '~'
        (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_port_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : Avoid '~' (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_self_launch_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) : Avoid '~'
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu) :=
  trv_north_avoids (.lo p (Tile.Construction.Travel.TrvControl.initial mu) 3)

theorem trv_tdn_launch_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (n : Nat) :
    Avoid '~' (Tile.Construction.Travel.TrvRoute.tdnLaunch p n) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

/-- TRAVEL/TDM overlap is allowed at the four original TDM/DELAY launches;
their receiving direction is proved internally rather than excluded. -/
theorem tdm_trv_agree_proof {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d') : d = d' := by
  rcases ht with ⟨gamma,hg,rfl,rfl⟩ | ⟨p,k,pi,rfl,rfl⟩ | ⟨p,k,rfl,rfl⟩
  · exact ((avoid_not_mem (trv_station_avoids gamma hg)) (tdm_has_tilde hm)).elim
  · by_cases hp : pi = .launch
    · subst pi
      change RecvTdm (Tile.Construction.Travel.TrvRoute.nextLaunch p k) d at hm
      change d = zm
      cases k with
      | tdmD => exact recvTdm_functional _ _ _ hm (trv_tdm_launch p.flip .D)
      | tdmT => exact recvTdm_functional _ _ _ hm (trv_tdm_launch p.flip .T)
      | delayD => exact recvTdm_functional _ _ _ hm (trv_delay_launch p.flip .D)
      | delayT => exact recvTdm_functional _ _ _ hm (trv_delay_launch p.flip .T)
      | contD => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .D)) (tdm_has_tilde hm)).elim
      | nextD => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .D)) (tdm_has_tilde hm)).elim
      | contT => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .T)) (tdm_has_tilde hm)).elim
      | nextT => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .T)) (tdm_has_tilde hm)).elim
      | tdn0 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 1)) (tdm_has_tilde hm)).elim
      | tdn1 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 4)) (tdm_has_tilde hm)).elim
      | tdn3 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 10)) (tdm_has_tilde hm)).elim
    · exact ((avoid_not_mem (trv_port_avoids p k pi hp)) (tdm_has_tilde hm)).elim
  · exact ((avoid_not_mem (trv_route_reset_avoids p k)) (tdm_has_tilde hm)).elim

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
    ∀ {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d'),
    d = d' :=
  @Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree_proof
end
