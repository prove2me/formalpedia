-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.th_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:06.509291+00:00
-- url     : https://prove2.me/submissions/7172e745-2cff-4e7e-872e-8bd1bf6029ea

import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem solution {D : D7} {S T : HSp D} (C : Ctx S T)
    {f f' : WO S T → ℂ} (hf : C.IsTh f) (hf' : C.IsTh f') :
    C.IsTh (f + f') := by
  refine ⟨?_, ?_, hf.cont.add hf'.cont, ?_⟩
  · intro γ w
    simp only [Pi.add_apply, hf.quasi γ w, hf'.quasi γ w, mul_add]
  · obtain ⟨U, hU, hu⟩ := hf.level
    obtain ⟨V, hV, hv⟩ := hf'.level
    refine ⟨U ⊓ V, hU.inter hV, ?_⟩
    intro u huv hfin
    funext w
    have h₁ := congrFun (hu u huv.1 hfin) w
    have h₂ := congrFun (hv u huv.2 hfin) w
    simpa only [heisO, Pi.add_apply, mul_add] using congrArg₂ (· + ·) h₁ h₂
  · intro k L hL hfin w
    exact (hf.smooth k L hL hfin w).add (hf'.smooth k L hL hfin w)
