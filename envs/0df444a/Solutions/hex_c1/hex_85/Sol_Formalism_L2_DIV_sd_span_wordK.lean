-- Prove2me | solution 1 for Formalism.L2.DIV.sd_span_wordK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:12.320346+00:00
-- url     : https://prove2.me/submissions/b06478b0-ed6e-4d50-8d3b-16cf23d35e14

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_0a.hex_27.Thm_Formalism_L2_DIV_sd_bDual
import Theorems.hex_c3.hex_e7.Thm_Formalism_L2_DIV_sd_span_image
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_DIV_sd_word_image
import Theorems.hex_7f.hex_77.Thm_Formalism_L2_DIV_sd_span_word

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable (K : Type) [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hE : Formalism.GradedWeylDivisibility.WeylEqDualNabla) (ν : Fin n → ℕ) (hν : Antitone ν) :
    Submodule.span (𝓞 K) (nbWord K ν) = Submodule.span (𝓞 K) (Set.range (sdDeltaK K ν)) := by
  have h : Submodule.span ℤ (nbWord ℚ ν) = Submodule.span ℤ (Set.range (sdDelta ν)) := by
    rw [sd_span_word, hE n n le_rfl ν hν, sd_bDual]
  rw [sd_word_image, sd_span_image (sdQK K _) _ _ h, ← Set.range_comp]
  rfl
end Formalism.L2.DIV
