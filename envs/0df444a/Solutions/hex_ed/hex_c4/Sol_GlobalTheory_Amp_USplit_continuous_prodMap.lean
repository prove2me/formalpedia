-- Prove2me | solution 1 for GlobalTheory.Amp.USplit.continuous_prodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:21.567135+00:00
-- url     : https://prove2.me/submissions/cc0125bd-73a2-4f89-adff-8aa22d4662fa

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Theorems.hex_9e.hex_a4.Thm_GlobalTheory_Amp_USplit_continuous_upperIn
import Theorems.hex_64.hex_75.Thm_GlobalTheory_Amp_USplit_continuous_upperOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.USplit
namespace GlobalTheory.Amp.USplit
theorem _root_.solution {r : ℕ} (β : Fin r → ℕ) : Continuous (prodMap β) := by
  have h1 : Continuous fun u : UT r → ℂ => upperIn β (fun p => u p.1) :=
    (continuous_upperIn β).comp (continuous_pi fun p => continuous_apply _)
  have h2 : Continuous fun u : UT r → ℂ => upperOff β (fun p => u p.1) :=
    (continuous_upperOff β).comp (continuous_pi fun p => continuous_apply _)
  exact continuous_pi fun p => (h1.matrix_mul h2).matrix_elem p.1.1 p.1.2
end GlobalTheory.Amp.USplit
