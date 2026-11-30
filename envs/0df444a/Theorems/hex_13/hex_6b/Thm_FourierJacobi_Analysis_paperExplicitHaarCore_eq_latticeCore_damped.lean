-- Prove2me | Theorems.hex_13.hex_6b.Thm_FourierJacobi_Analysis_paperExplicitHaarCore_eq_latticeCore_damped
-- name    : FourierJacobi.Analysis.paperExplicitHaarCore_eq_latticeCore_damped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:38:36.07278+00:00
-- url     : https://prove2.me/theorems/136ba2e7-0af6-5984-a86a-974f28d46f5d
-- title:
--   Analysis: paper Explicit Haar Core eq lattice Core damped
-- statement:
--   The Analysis construction uses the paper Explicit Haar Core eq lattice Core damped property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarLimits.lean#L33-L40
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/HaarLimits.lean#L33-L40

import Definitions.hex_a4.hex_e3.Def_FourierJacobi_Analysis_HaarCoreAssembly
import Definitions.hex_ed.hex_5e.Def_FourierJacobi_Analysis_HaarLimits
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations FourierJacobi.Measure
open MeasureTheory Filter
open scoped Topology
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
local notation "qK" => (residueCardinality K : ℝ)

theorem FourierJacobi.Analysis.paperExplicitHaarCore_eq_latticeCore_damped
    (a b d : ℂ) (T : ℝ) (hq : 2 < qK) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hT₀ : 0 < T) (hT₁ : T < 1) (hd₀ : inverseSqrt qK ≤ ‖d‖) (hd₁ : ‖d‖ ≤ 1)
    (π : Kˣ) (hπ : localFieldValuation K (π : K) = (1 : WithTop ℤ)) :
    paperExplicitHaarCore K a b d T π = latticeCore qK a b d T := by sorry
