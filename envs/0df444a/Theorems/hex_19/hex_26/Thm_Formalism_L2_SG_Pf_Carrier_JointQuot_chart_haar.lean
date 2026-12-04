-- Prove2me | Theorems.hex_19.hex_26.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_chart_haar
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.chart_haar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:37.123384+00:00
-- url     : https://prove2.me/theorems/1926efb5-7717-5eaa-ba10-37edc9f558d3
-- title:
--   Joint Quot: chart haar
-- statement:
--   The Joint Quot construction uses the chart haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L42-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean#L42-L133

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.chart_haar (S : Set H) (κ : H → C) (φ : C → H) (μC : Measure C) (hκ : Continuous κ) (hφ : Continuous φ)
    (hφS : ∀ c, φ c ∈ S) (hφκ : ∀ y ∈ S, φ (κ y) = y) (hκφ : ∀ c, κ (φ c) = c)
    (h1 : (1 : H) ∈ S) (hmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hL : ∀ s ∈ S, MeasurePreserving (fun c => κ (s * φ c)) μC μC)
    (hI : MeasurePreserving (fun c => κ (φ c)⁻¹) μC μC)
    [SigmaFinite μC] [IsFiniteMeasureOnCompacts μC] [Measure.IsOpenPosMeasure μC] [Nonempty C] :
    SigmaFinite (μC.map φ) ∧ μC.map φ ≠ 0 ∧ μC.map φ Sᶜ = 0 ∧
      (∀ s ∈ S, (μC.map φ).map (fun x => s * x) = μC.map φ) ∧
      (μC.map φ).map (fun s => s⁻¹) = μC.map φ ∧ (μC.map φ).map κ = μC ∧
      ∃ b : H → ℝ≥0∞, Measurable b ∧ (∀ x, b x ≠ ⊤) ∧ ∀ x, ∫⁻ s, b (s * x) ∂(μC.map φ) = 1 := by sorry
