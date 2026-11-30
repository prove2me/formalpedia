-- Prove2me | solution 1 for Formalism.L2.Th1.H.stdH_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:51:46.295463+00:00
-- url     : https://prove2.me/submissions/a4f0aba4-4fce-42d2-86f2-d0c4bdd287c4

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Theorems.hex_b9.hex_59.Thm_Formalism_L2_Th1_H_herm_scale
import Theorems.hex_39.hex_91.Thm_Formalism_L2_Th1_F_Homog_herm_scale
import Theorems.hex_e1.hex_3e.Thm_Formalism_L2_Th1_H_stdH_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.F (scalePair)
namespace Formalism.L2.Th1.H
theorem _root_.solution (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (n : Type*) [Fintype n] [DecidableEq n] (z w : n → ℂ) :
    stdH (scalePair L c hc) n (c • z) (c • w) = stdH L n z w := by
  simp only [stdH_apply, Pi.smul_apply, smul_eq_mul, herm_scale]
end Formalism.L2.Th1.H
