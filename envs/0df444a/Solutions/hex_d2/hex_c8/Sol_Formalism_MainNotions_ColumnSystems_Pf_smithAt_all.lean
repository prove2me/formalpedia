-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.smithAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:19:42.692706+00:00
-- url     : https://prove2.me/submissions/702548dc-3893-4e80-8e87-5aacaa050344

import Definitions.hex_bb.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FockZeroRight
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_81.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockFG
import Theorems.hex_78.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockFG_all
import Theorems.hex_11.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_smithData_seg
import Theorems.hex_92.hex_f5.Thm_Formalism_MainNotions_G_dvrOfStd_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : SmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS _ _ j
  exact smithData_seg X.p X.m _ _ _ _ fun b => blockFG_all O X.p X.m _ _ _ _ _ b (dvrOfStd hS) (dvrOfStd_sq hS)
end Formalism.MainNotions.ColumnSystems.Pf
