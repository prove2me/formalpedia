-- Prove2me | solution 1 for GlobalTheory.DiscEval.Tends.shiftIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:28.644809+00:00
-- url     : https://prove2.me/submissions/7f4fa135-fbc6-4bc0-9c94-18b2bcc422e2

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable {p : ℕ} {A K C B : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B]
  {i : C →+* B} {κ : K →+* B} {a : A →+* K}
namespace GlobalTheory.DiscEval
namespace Tends
theorem _root_.solution {s : ℕ → B} {y : B} (h : Tends p i s y) : Tends p i (fun n => s (n + 1)) y :=
  fun r => (h r).imp fun N hN n hn => hN (n + 1) (by omega)
end Tends
end GlobalTheory.DiscEval
