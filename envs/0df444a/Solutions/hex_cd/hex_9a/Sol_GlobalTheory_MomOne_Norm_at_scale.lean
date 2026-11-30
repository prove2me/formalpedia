-- Prove2me | solution 1 for GlobalTheory.MomOne.Norm.at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:06.883382+00:00
-- url     : https://prove2.me/submissions/9e32aaed-043d-494d-8d29-46695f58ec42

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
import Theorems.hex_30.hex_6c.Thm_GlobalTheory_MomOne_Norm_cc_subst
import Theorems.hex_49.hex_e9.Thm_GlobalTheory_MomOne_Norm_hat_scale
import Theorems.hex_7c.hex_6b.Thm_GlobalTheory_MomOne_MulSeries_mulS_laws
import Theorems.hex_5b.hex_0d.Thm_GlobalTheory_MomOne_Shift_shift_laws
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_T_cpSeriesMultiplicativeShift_comp_and_subst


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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.Norm
theorem _root_.solution (M : Mdl q) {ω : ℂ_[q]} (h : M.MChart ω) {a : ℤ_[q]} {ξ : ℂ_[q]} {n k : ℕ} {y : ℂ}
    (hξ : ξ ^ (q ^ n) = 1) (hk : ‖a - (k : ℤ_[q])‖ ≤ (q : ℝ) ^ (-(n : ℤ))) (hy : M.At ω (ξ ^ k) y) :
    M.At (ω * zc a) ξ y := by
  obtain ⟨hm, -⟩ := MulSeries.mulS_laws q
  obtain ⟨-, h0, -, -⟩ := hm a
  obtain ⟨h1, h2⟩ := (GlobalTheory.T.cpSeriesMultiplicativeShift_comp_and_subst q).2 ξ n k a _ hξ hk ⟨1, h.2.2.1⟩
  obtain ⟨s, h3, h4⟩ := hy
  refine ⟨s, h1, ?_⟩
  rw [hat_scale, ← (Shift.shift_laws q ξ h1).2.2.2.2.1, h2, cc_subst h0,
    (Shift.shift_laws q _ h3).2.2.2.2.1, h4]
end GlobalTheory.MomOne.Norm
