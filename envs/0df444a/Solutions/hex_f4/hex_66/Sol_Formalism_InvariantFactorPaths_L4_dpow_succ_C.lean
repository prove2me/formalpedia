-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.dpow_succ_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T09:55:29.587299+00:00
-- url     : https://prove2.me/submissions/57a00b96-4ea7-4d4e-a288-93efbad14d39

import Definitions.hex_eb.hex_ba.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementE
import Definitions.hex_3d.hex_85.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FiltrationBotHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_fb.hex_ac.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersModP
import Theorems.hex_d5.hex_5d.Thm_Formalism_InvariantFactorPaths_L4_glAct_C
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (LL : Letters N) (j : ℕ)
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (c : Fin r) (a : ℚ_[p]) (k : ℕ) : dpow p LL j c (k + 1) (C a) = 0 := by
  simp only [dpow, LinearMap.smul_apply]
  rw [pow_succ, Module.End.mul_apply, glAct_C, map_zero, smul_zero]
end Formalism.InvariantFactorPaths.L4
