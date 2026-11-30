-- Prove2me | solution 1 for GlobalTheory.FockAlg.FinHarm.DegZero.map_lowDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:01:09.184174+00:00
-- url     : https://prove2.me/submissions/884a3ce5-bf2e-4e74-a37a-20db92052c54

import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.FinHarm
variable {σ : Type}
namespace GlobalTheory.FockAlg.FinHarm
namespace DegZero
theorem _root_.solution {K : Module.End ℂ (MvPolynomial σ ℂ)} (hK : DegZero K) (N : ℕ)
    {P : MvPolynomial σ ℂ} (hP : P ∈ lowDeg σ N) : K P ∈ lowDeg σ N := by
  have hle : lowDeg σ N ≤ (lowDeg σ N).comap K :=
    iSup_le fun d x hx => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem d (hK d x hx))
  exact hle hP
end DegZero
end GlobalTheory.FockAlg.FinHarm
