-- Prove2me | solution 1 for GlobalTheory.LocFub.TopDens.dz_mul_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:41.583225+00:00
-- url     : https://prove2.me/submissions/ba97c31f-8a28-4e51-a3f1-7bacc177d53e

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.LocFub GlobalTheory.LocFub.TopDens
namespace GlobalTheory.LocFub.TopDens
theorem _root_.solution {n : ℕ} (a : Fin n) : dz a * (sym (a, a) : Alt n) = 0 ∧ dzb a * (sym (a, a) : Alt n) = 0 := by
  constructor
  · change dz a * (dz a * dzb a) = 0
    rw [← mul_assoc, dz, ExteriorAlgebra.ι_sq_zero, zero_mul]
  · rw [Subalgebra.mem_center_iff.1 (sym (a, a)).2]
    change (dz a * dzb a) * dzb a = 0
    rw [mul_assoc, dzb, ExteriorAlgebra.ι_sq_zero, mul_zero]
end GlobalTheory.LocFub.TopDens
