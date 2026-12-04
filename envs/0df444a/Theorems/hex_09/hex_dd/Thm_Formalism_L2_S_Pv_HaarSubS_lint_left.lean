-- Prove2me | Theorems.hex_09.hex_dd.Thm_Formalism_L2_S_Pv_HaarSubS_lint_left
-- name    : Formalism.L2.S.Pv.HaarSubS.lint_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:50.995178+00:00
-- url     : https://prove2.me/theorems/09dd925c-8f4c-5025-87e6-92293ece27cb
-- title:
--   Haar Sub S: lint left
-- statement:
--   The Haar Sub S construction uses the lint left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L27-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L27-L55

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem Formalism.L2.S.Pv.HaarSubS.lint_left {μN μH : Measure G} [SFinite μN] [SFinite μH] {N H : Set G} {n₀ h₀ : G}
    (hn₀ : n₀ ∈ N) (hh₀ : h₀ ∈ H) (hNl : ∀ n ∈ N, μN.map (fun x => n * x) = μN)
    (hHl : ∀ h ∈ H, μH.map (fun x => h * x) = μH)
    (hconj : ∀ h ∈ H, μN.map (fun x => h * x * h⁻¹) = μN)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ n, ∫⁻ h, f (n₀ * h₀ * (n * h)) ∂μH ∂μN = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN := by sorry
