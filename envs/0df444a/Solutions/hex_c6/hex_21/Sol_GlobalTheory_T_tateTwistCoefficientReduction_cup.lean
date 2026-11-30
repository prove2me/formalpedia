-- Prove2me | solution 1 for GlobalTheory.T.tateTwistCoefficientReduction_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T01:34:33.806076+00:00
-- url     : https://prove2.me/submissions/618b16e3-2c9f-4163-ae69-570fb0e72c47

import Mathlib
import Definitions.hex_3e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCoefficientReductionCup
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCoefficientReductionCupStatement
import Theorems.hex_48.hex_1b.Thm_GlobalTheory_EtC_RedCup_reduction_cup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ (E : Spc) {n m i j : ℤ} (a : Ht Q E n i) (b : Ht Q E m j), red Q q E _ _ (cup Q a b) = cup q (red Q q E _ _ a) (red Q q E _ _ b) := by
  first | (exact @GlobalTheory.EtC.RedCup.reduction_cup) | (exact GlobalTheory.EtC.RedCup.reduction_cup) | (intros; apply GlobalTheory.EtC.RedCup.reduction_cup  <;> assumption)
end _root_.GlobalTheory.T
