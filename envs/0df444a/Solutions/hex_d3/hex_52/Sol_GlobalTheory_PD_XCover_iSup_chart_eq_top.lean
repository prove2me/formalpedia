-- Prove2me | solution 1 for GlobalTheory.PD.XCover.iSup_chart_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:39:55.196484+00:00
-- url     : https://prove2.me/submissions/b0fca4cb-2641-4812-a32a-6385e56daddf

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairwiseDisjointTriangularCells
import Theorems.hex_16.hex_ac.Thm_GlobalTheory_PD_XCover_mem_span_X_of_pos
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
namespace GlobalTheory.PD.XCover
theorem _root_.solution (d : ℕ) : ⨆ i, chart d i = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _
    ((HomogeneousIdeal.toIdeal_irrelevant_le _).2 fun _ hn _ hf => mem_span_X_of_pos hn hf)
end GlobalTheory.PD.XCover
