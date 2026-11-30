-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.gram_bound_exponent_of_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:48:18.234054+00:00
-- url     : https://prove2.me/submissions/db1ac0f0-fd6f-4d19-a9f1-82f2e0809f5d

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_fd.hex_a4.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_unconditional_of_sat
import Theorems.hex_ba.hex_23.Thm_Formalism_InvariantFactorPaths_L4_numeric_product_inequality
import Theorems.hex_1b.hex_06.Thm_Formalism_InvariantFactorPaths_L4_lg_nonneg
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_TM_lg_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hR : ResSatLThm) : GramBoundUnconditionalExponent := by
  intro p hp K r hr0 LLw q J M ρ a κ hr hρ hv htot hκ
  apply gram_bound_unconditional_of_sat hR p K r LLw J M ρ κ hr hρ hv
  have h1 := numeric_product_inequality p a r (LLw.total + r - 1) (by omega)
  have h2 := numeric_product_inequality p a r (4 * LLw.total + r - 1) (by omega)
  have h3 := lg_nonneg p a r
  unfold kapC
  generalize r.choose 2 * Nat.log p (LLw.total + r - 1) = X at h1 ⊢
  generalize r.choose 2 * Nat.log p (4 * LLw.total + r - 1) = Z at h2 ⊢
  push_cast
  have a1 : ((K : ℝ) + 5) * (X : ℝ) ≤ ((K : ℝ) + 5) * ((r : ℝ) ^ 2 / 2 * lgV2 p a r) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have a2 : 0 ≤ (K : ℝ) * ((r : ℝ) ^ 2 * lgV2 p a r) := mul_nonneg (by positivity) h3
  nlinarith [a1, a2, h2, h3, hκ]
end Formalism.InvariantFactorPaths.L4
