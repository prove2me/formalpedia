-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurable_largest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:48:50.128589+00:00
-- url     : https://prove2.me/submissions/38739bb6-4134-43b2-8b8b-e31754f2a097

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_cd.hex_5e.Thm_GlobalTheory_FlagMeas_measurable_muMin
import Theorems.hex_d7.hex_40.Thm_GlobalTheory_FlagMeas_largest_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hN : N.FG) (h0 : N ≠ ⊥) :
    Measurable fun x : I.GA => largestSize (bas I) (frm I x) N := by
  rw [show (fun x : I.GA => largestSize (bas I) (frm I x) N) = fun x => Real.exp (cE I - muMin (rho I x) N) from
    funext fun x => largest_eq I x N hN h0]
  exact (measurable_const.sub (measurable_muMin I N hN h0)).exp
end GlobalTheory.FlagMeas
