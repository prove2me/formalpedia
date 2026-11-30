-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.continuity_of_sobolev_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:11.932501+00:00
-- url     : https://prove2.me/submissions/b2085abd-5acf-41b3-ac1a-24db27f137bb

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Theorems.hex_a2.hex_19.Thm_Formalism_IndefR_Tow_SobPf_oneProd_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (h4 : SobChart) (h5 : FoldCont) : Cont1 := by
  intro n H _ _ G s π hs hπ w hw l hl ε hε
  obtain ⟨d, Y, hY, hch⟩ := h4 G s hs
  have hc := h5 G π hπ w hw l hl d Y hY
  have h0 : dL π l (π (oneProd Y 0) w) = dL π l w := by
    rw [oneProd_zero, hπ.1, ContinuousLinearMap.one_apply]
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc 0 ε hε
  obtain ⟨δ, hδ, hδc⟩ := hch η hη
  refine ⟨δ, hδ, fun g hg hgd => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hδc g hg hgd
  have htn : dist t 0 < η := by
    rw [dist_zero_right]
    exact (pi_norm_lt_iff hη).2 fun i => by rw [Real.norm_eq_abs]; exact ht i
  have h1 := hηc t htn
  beta_reduce at h1
  rw [dist_eq_norm, h0] at h1
  exact h1
end Formalism.IndefR.Tow.SobPf
