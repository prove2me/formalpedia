-- Prove2me | solution 1 for GlobalTheory.TubeDeriv.Jet.lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:55:58.80598+00:00
-- url     : https://prove2.me/submissions/1a924f0a-a4dc-4006-8d8f-298810ca278c

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_b3.hex_6f.Thm_GlobalTheory_TubeDeriv_Jet_clm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.TubeDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.TubeDeriv
namespace Jet
theorem _root_.solution [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℂ) : Jet (fun x => L x) 0 (fun x => L x) := Jet.congr (Jet.clm (LinearMap.toContinuousLinearMap L)) (fun _ => rfl) rfl (fun _ => rfl)
end Jet
end GlobalTheory.TubeDeriv
