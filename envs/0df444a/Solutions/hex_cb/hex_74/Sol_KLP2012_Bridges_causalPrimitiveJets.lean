-- Prove2me | solution 1 for KLP2012.Bridges.causalPrimitiveJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:00:11.922741+00:00
-- url     : https://prove2.me/submissions/4f8a86b9-0250-4aa2-bfaa-b12d0e6b83c2

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
import Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ)
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0)) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    ∀ s > 0,
      DifferentiableAt ℝ C s ∧ DifferentiableAt ℝ (deriv C) s := by
  change ∀ s > 0, _
  intro s hs
  let C (a : ℝ → ℝ) (x : ℝ) := ∫ u in Ioo (0:ℝ) x,a u*Wbar V (x-u)
  obtain ⟨hMono,hVpos,hPrim,_⟩ := Bridges.scalePrimitiveCausal V hV0 hVp hVmon
  obtain ⟨hPC,hPD,_⟩ := Bridges.scalePrimitiveDerivatives V hV0 hVp hVcont hVmon
  have hP0 (t : ℝ) (ht : t≤0) : Wbar V t=0 := by
    rcases lt_or_eq_of_le ht with h|h
    · exact hPrim t h
    · subst t; simp [Wbar]
  have locInt (w w' : ℝ → ℝ) (hh : ∀ t ≥ 0,HasDerivAt w (w' t) t) (x : ℝ) :
      IntegrableOn w (Ioo (0:ℝ) x) := by
    have hh' : ContinuousOn w (Icc (0:ℝ) x) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
    exact (hh'.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hD (w w' : ℝ → ℝ) (hh : ∀ t≥0, HasDerivAt w (w' t) t)
      (x : ℝ) (hx : 0<x) :
      HasDerivAt (C w) (∫ u in Ioo (0:ℝ) x,w u*V (x-u)) x :=
    Bridges.causalConvolutionFirstDerivative (Wbar V) V w hPC hVm hP0 hV0 hPD
      (x+1) x hx (by linarith) _ (Bridges.scalePrimitiveLipschitzOnIic V hMono hVpos (x+1))
      (locInt w w' hh (x+1))
  have hD2 (w w' : ℝ → ℝ) (hh : ∀ t≥0,HasDerivAt w (w' t) t)
      (hc : ContinuousOn w' (Ici 0)) : DifferentiableAt ℝ (deriv (C w)) s :=
    (Bridges.causalConvolutionSecondDerivative (C w) V w w' hVcont hh hc (hD w w' hh) s hs).differentiableAt
  exact ⟨(hD ρ ρ' hρ s hs).differentiableAt,hD2 ρ ρ' hρ hρ'⟩
