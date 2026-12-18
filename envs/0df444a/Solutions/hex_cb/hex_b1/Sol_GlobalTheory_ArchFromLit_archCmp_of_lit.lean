-- Prove2me | solution 1 for GlobalTheory.ArchFromLit.archCmp_of_lit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:53:09.990638+00:00
-- url     : https://prove2.me/submissions/70a4b609-8ba2-4248-8389-798eabcd3532

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_a0.hex_40.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_PhtCmp
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnTwistedArgsFirst
import Definitions.hex_fe.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnTwistedArgsSecond
import Definitions.hex_74.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanCompatOfLiterature
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_PhtCompare_phtCmp
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_b4.hex_d0.Thm_GlobalTheory_T_column_twisted_args_first
import Theorems.hex_b7.hex_6c.Thm_GlobalTheory_T_column_twisted_args_second
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.ArchFromLit
namespace GlobalTheory.ArchFromLit
theorem _root_.solution : LitLoc → LitAut → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ArchCmp hL := by
  intro hLoc hAut hL
  exact
    { pht := GlobalTheory.PhtCompare.phtCmp
      lp := GlobalTheory.T.column_twisted_args_first hAut.art hLoc.chev hLoc.brauer hLoc.conv hLoc.exh hLoc.cos hLoc.bz hL
      cg := GlobalTheory.T.column_twisted_args_second hL hAut.fin hAut.js.1 hAut.cusp }
end GlobalTheory.ArchFromLit
