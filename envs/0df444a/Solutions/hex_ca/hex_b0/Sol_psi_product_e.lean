-- Prove2me | solution 1 for psi_product_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:03:15.267764+00:00
-- url     : https://prove2.me/submissions/f91f81cc-f1b8-471f-805a-5127d29c29e3

import Mathlib
import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_c3.hex_f0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiProdE
import Theorems.hex_47.hex_d1.Thm_product_formula_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
theorem _root_.solution : ∀ D : Formalism.BasicNotions.D7, Formalism.L2.SG.Pf.Coef.PsiProdE D := fun D x =>
  (product_formula_e D.host.F D.host.E _ D.sp.cm.deg2 (fun p => D.s.atP p)).2 x
