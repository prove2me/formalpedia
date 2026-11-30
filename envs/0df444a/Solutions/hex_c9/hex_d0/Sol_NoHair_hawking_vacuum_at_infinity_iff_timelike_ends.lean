-- Prove2me | solution 1 for NoHair.hawking_vacuum_at_infinity_iff_timelike_ends
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-23T09:41:08.838846+00:00
-- url     : https://prove2.me/submissions/6db0e51b-1fb3-4e3e-92cd-310c591eb718

import Theorems.hex_73.hex_6b.Thm_NoHair_asymptoticallyFlatEnd_chronology_stabilizes
import Theorems.hex_01.hex_21.Thm_NoHair_asymptoticallyFlatEnd_timelike_restriction
import Theorems.hex_dd.hex_7f.Thm_NoHair_timelike_reference_end_chronology_at_infinity
import Definitions.hex_f8.hex_c3.Def_NoHair_kerrNewman

open NoHair Set
open scoped ContDiff Manifold BigOperators

theorem solution {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold 𝓘(ℝ,E4) ∞ M] [IsManifold 𝓘(ℝ,E4) ω M]
    (g F : BilinField M) (T : VecField M) (φ : ℝ → M → M)
    (hl : IsLorentzian g) (hsm : IsSmoothBilinField g) (hsF : IsSmoothBilinField F)
    (h2 : IsTwoForm F) (hT : IsTimeOrientation g T) (hem : IsElectrovac g F)
    (hφ : IsSymmetryFlow g F φ) (hvac : ∀ x, F x = 0) (han : IsAnalyticBilinField g) :
    (∀ E : AsymptoticallyFlatEnd g F φ,
      let A := fun R : ℝ => E.ψ '' exteriorRegion R
      let D := domainOfOuterCommunicationsAtInfinity g T A E.R
      let H := futureEventHorizonAtInfinity g T A E.R
      IsGloballyHyperbolicOn g T D → (chronoPastAtInfinity g T A E.R)ᶜ.Nonempty →
      IsConnected H → IsNondegenerateHorizon g F H D →
      ∃ m a : ℝ, IsKerrNewmanBlackHoleParams m a 0 ∧ IsKerrNewmanDOC g F D m a 0) ↔
    (∀ E : AsymptoticallyFlatEnd g F φ, (∀ x ∈ E.region, g x (flowGenerator φ x) (flowGenerator φ x) < 0) → IsStationaryBlackHole g F T φ E →
      IsNondegenerateHorizon g F (futureEventHorizon g T E.region)
        (domainOfOuterCommunications g T E.region) →
      ∃ m a : ℝ, IsKerrNewmanBlackHoleParams m a 0 ∧
        IsKerrNewmanDOC g F (domainOfOuterCommunications g T E.region) m a 0) := by
  constructor
  · intro classify E hK bh hn
    obtain ⟨hp,_,hd,hh⟩ := timelike_reference_end_chronology_at_infinity E hl hsm T hT hφ hK
    let A := fun R : ℝ => E.ψ '' exteriorRegion R
    change chronoPastAtInfinity g T A E.R = chronoPastSet g T E.region at hp
    change domainOfOuterCommunicationsAtInfinity g T A E.R = domainOfOuterCommunications g T E.region at hd
    change futureEventHorizonAtInfinity g T A E.R = futureEventHorizon g T E.region at hh
    have hg' : IsGloballyHyperbolicOn g T (domainOfOuterCommunicationsAtInfinity g T A E.R) := hd.symm ▸ bh.globallyHyperbolic
    have hb' : (chronoPastAtInfinity g T A E.R)ᶜ.Nonempty := by rw [hp]; exact bh.blackHole_nonempty
    have hc' : IsConnected (futureEventHorizonAtInfinity g T A E.R) := hh.symm ▸ bh.horizon_connected
    have hn' : IsNondegenerateHorizon g F (futureEventHorizonAtInfinity g T A E.R)
        (domainOfOuterCommunicationsAtInfinity g T A E.R) := by rwa [hh,hd]
    obtain ⟨m,a,hm,hiso⟩ := classify E hg' hb' hc' hn'
    exact ⟨m,a,hm,hd ▸ hiso⟩
  · intro classify E
    let A := fun R : ℝ => E.ψ '' exteriorRegion R
    change IsGloballyHyperbolicOn g T (domainOfOuterCommunicationsAtInfinity g T A E.R) →
      (chronoPastAtInfinity g T A E.R)ᶜ.Nonempty → IsConnected (futureEventHorizonAtInfinity g T A E.R) →
      IsNondegenerateHorizon g F (futureEventHorizonAtInfinity g T A E.R) (domainOfOuterCommunicationsAtInfinity g T A E.R) →
      ∃ m a : ℝ, IsKerrNewmanBlackHoleParams m a 0 ∧ IsKerrNewmanDOC g F (domainOfOuterCommunicationsAtInfinity g T A E.R) m a 0
    intro hglob hblack hconn hn
    let R₀ := max E.R (16 * |E.C|)
    have hR : E.R ≤ R₀ := le_max_left _ _
    have hC : 16 * |E.C| ≤ R₀ := le_max_right _ _
    have hc : E.C ≤ R₀ := by linarith [le_abs_self E.C,abs_nonneg E.C]
    obtain ⟨E',_,_,_,him,hK⟩ := asymptoticallyFlatEnd_timelike_restriction g F φ E R₀ hR hc
    obtain ⟨hp,_,hd,hh⟩ := asymptoticallyFlatEnd_chronology_stabilizes E hl hsm T hT R₀ hR hC
    change chronoPastAtInfinity g T A E.R = chronoPastSet g T (A R₀) at hp
    change domainOfOuterCommunicationsAtInfinity g T A E.R = domainOfOuterCommunications g T (A R₀) at hd
    change futureEventHorizonAtInfinity g T A E.R = futureEventHorizon g T (A R₀) at hh
    change E'.region = A R₀ at him
    rw [←him] at hp hd hh
    have bh : IsStationaryBlackHole g F T φ E' :=
      { lorentzian := hl, smooth_metric := hsm, smooth_field := hsF, twoForm := h2,
        timeOrientation := hT, electrovac := hem, stationary := hφ,
        globallyHyperbolic := hd ▸ hglob,
        blackHole_nonempty := by change (chronoPastSet g T E'.region)ᶜ.Nonempty; rwa [←hp],
        horizon_connected := hh ▸ hconn }
    have hn' : IsNondegenerateHorizon g F (futureEventHorizon g T E'.region)
        (domainOfOuterCommunications g T E'.region) := by rwa [←hh,←hd]
    obtain ⟨m,a,hm,hiso⟩ := classify E' hK bh hn'
    exact ⟨m,a,hm,hd.symm ▸ hiso⟩
