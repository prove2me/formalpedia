-- Prove2me | solution 1 for Formalism.L2.DIV.sd_span_bidK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:27.960842+00:00
-- url     : https://prove2.me/submissions/f64f60af-ebda-4d68-9609-05b8612c1409

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_c3.hex_e7.Thm_Formalism_L2_DIV_sd_span_image
import Theorems.hex_b1.hex_7e.Thm_Formalism_L2_DIV_sd_bid_image
import Theorems.hex_dc.hex_13.Thm_Formalism_L2_DIV_sd_span_bid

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
theorem _root_.solution (ν : Fin n → ℕ) :
    Submodule.span (𝓞 K) (bideterminantsOfShape K ν) = Submodule.span (𝓞 K) (Set.range (sdBetaK K ν)) := by
  rw [sd_bid_image, sd_span_image (sdQK K _) _ _ (sd_span_bid ν), ← Set.range_comp]
  rfl
end Formalism.L2.DIV
