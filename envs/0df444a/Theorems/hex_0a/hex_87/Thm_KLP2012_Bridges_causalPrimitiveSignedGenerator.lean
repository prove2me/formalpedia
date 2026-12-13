-- Prove2me | Theorems.hex_0a.hex_87.Thm_KLP2012_Bridges_causalPrimitiveSignedGenerator
-- name    : KLP2012.Bridges.causalPrimitiveSignedGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:58:38.230538+00:00
-- url     : https://prove2.me/theorems/0a873b4d-bca6-56b2-abc8-5fcac864ad98
-- title:
--   Generator of a causal scale primitive with a signed driver
-- statement:
--   Add and subtract a sufficiently large constant driver and apply the two positive causal-generator identities. Then subtract their local generator jets and integrals.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.causalPrimitiveSignedGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0<d) (V : ℝ → ℝ) (hV : IsScaleFunction L d V)
    (hVc : ContDiffOn ℝ 1 V (Ioi 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρM : Measurable ρ)
    (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0))
    (k : ℝ) (hk : 0 ≤ k) (hρk : ∀ t≥0, 0≤ρ t+k)
    (s : ℝ) (hs : 0<s) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    L.GeneratorIntegrable C s ∧ discountedGenerator L d C s = ∫ u in Ioo (0:ℝ) s,ρ u  := by sorry
