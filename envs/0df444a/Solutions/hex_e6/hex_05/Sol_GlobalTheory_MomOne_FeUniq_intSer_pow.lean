-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.intSer_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:01.385443+00:00
-- url     : https://prove2.me/submissions/31e4c6a8-47e6-441b-9ba9-31211eca3b4c

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Theorems.hex_a8.hex_c3.Thm_GlobalTheory_MomOne_FeUniq_intSer_mul
import Theorems.hex_c0.hex_9b.Thm_GlobalTheory_MomOne_FeUniq_intSer_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (n : ℕ) : Bd 1 (f ^ n) := by
  induction n with
  | zero => simpa using intSer_C (q := q) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact intSer_mul ih hf
end GlobalTheory.MomOne.FeUniq
