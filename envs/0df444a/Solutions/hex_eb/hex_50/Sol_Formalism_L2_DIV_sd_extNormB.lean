-- Prove2me | solution 1 for Formalism.L2.DIV.sd_extNormB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:17:42.8839+00:00
-- url     : https://prove2.me/submissions/d6937a64-c679-4732-8d52-291077688c22

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_0f.hex_aa.Thm_Formalism_L2_DIV_sd_fockB_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Col_map_extremal
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal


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
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) : extNormB K lam = ∏ τ, algebraMap ℚ K (sdC (lam τ).natW) := by
  unfold extNormB
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← map_extremal (algebraMap ℚ K), sd_fockB_map]
  rfl
end Formalism.L2.DIV
