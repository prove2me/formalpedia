-- Prove2me | solution 1 for GlobalTheory.EulerSum.euler_product_intVec_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:49.687692+00:00
-- url     : https://prove2.me/submissions/9693ac13-c720-4e26-8e4a-1cc05ef0d1b2

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_15.hex_03.Thm_GlobalTheory_EulerSum_hasProd_tsum_finsupp_ennreal
import Theorems.hex_b3.hex_79.Thm_GlobalTheory_EulerSum_tsum_finsupp_eq_tprod_ennreal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution {I : Type} (n : ℕ) (f : I → (Fin n → ℤ) → ℝ≥0∞)
    (hf0 : ∀ v, f v 0 = 1) :
    HasProd (fun v => ∑' x, f v x) (∑' l : I →₀ (Fin n → ℤ), l.prod f) ∧
      ∑' l : I →₀ (Fin n → ℤ), l.prod f = ∏' v, ∑' x, f v x :=
  ⟨hasProd_tsum_finsupp_ennreal f hf0, tsum_finsupp_eq_tprod_ennreal f hf0⟩
end GlobalTheory.EulerSum
