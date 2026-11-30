-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.toElement_ofScottContinuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:11.015792+00:00
-- url     : https://prove2.me/submissions/54a5c662-914b-4f7a-923a-d52ef3716db9

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
import Theorems.hex_1e.hex_98.Thm_Scott1982_InfoSys_closure_le_element
import Theorems.hex_48.hex_ec.Thm_Scott1982_InfoSys_directedSup_carrier_eq_union
import Theorems.hex_e0.hex_ec.Thm_Scott1982_InfoSys_eq_directedSup_finiteApproximants


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
open Scott1982.InfoSys.ApproximableMap
variable {A : InfoSys α} {B : InfoSys β}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (g : ScottContinuous A B) (x : A.Element) :
    (ofScottContinuous g).toElement x = g.toFun x := by
  refine le_antisymm ?_ ?_
  · intro Y ⟨u, hu, ⟨huCon, _, hsub⟩⟩
    have : A.closure u huCon ≤ x := A.closure_le_element x huCon hu
    exact g.mono this (hsub (Finset.mem_coe.2 (Finset.mem_singleton_self Y)))
  · intro Y hY
    let S := A.finiteApproximants x
    have hne := A.nonempty_finiteApproximants x
    have hdir := A.directed_finiteApproximants x
    have hx : x = A.directedSup S hne hdir := A.eq_directedSup_finiteApproximants x
    have hdirImg := directed_image hdir g.toFun g.mono'
    have hneImg := nonempty_image hne g.toFun
    have hg : g.toFun x = B.directedSup (g.toFun '' S) hneImg hdirImg := by
      have h1 : g.toFun x = g.toFun (A.directedSup S hne hdir) := congrArg g.toFun hx
      have h2 : g.toFun (A.directedSup S hne hdir) =
          B.directedSup (g.toFun '' S) hneImg hdirImg :=
        g.map_directedSup S hne hdir
      exact h1.trans h2
    have hY' : Y ∈ (B.directedSup (g.toFun '' S) hneImg hdirImg).carrier := by
      rw [← hg]; exact hY
    have hY'' : Y ∈ B.familyUnionCarrier (g.toFun '' S) := by
      rwa [← B.directedSup_carrier_eq_union (g.toFun '' S) hneImg hdirImg]
    obtain ⟨z, hz, hYz⟩ := hY''
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨u, hu, huX, rfl⟩ := hy
    refine ⟨u, huX, ⟨hu, B.con_sing Y, ?_⟩⟩
    intro b hb
    have : b = Y := Finset.mem_singleton.mp (Finset.mem_coe.1 hb)
    subst this
    exact hYz
end Scott1982.InfoSys.ApproximableMap
