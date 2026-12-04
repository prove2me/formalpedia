-- Prove2me | solution 1 for GlobalTheory.Core.Diag.sDiagOn_of_sDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:40.615979+00:00
-- url     : https://prove2.me/submissions/313e689c-c532-478d-810b-db414d86670f

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_fa.hex_79.Thm_GlobalTheory_Core_Diag_sDiagG_of_sDiag
import Theorems.hex_ec.hex_a3.Thm_GlobalTheory_Core_Diag_sDiagAtLed_of_sDiagG
import Theorems.hex_b4.hex_29.Thm_GlobalTheory_Core_Diag_sDiagOn_of_sDiagAtLed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
namespace GlobalTheory.Core.Diag
theorem _root_.solution {c : ℝ} (h : SDiag c) (S : Set ℝ) : SDiagOn S c :=
  sDiagOn_of_sDiagAtLed (sDiagAtLed_of_sDiagG (sDiagG_of_sDiag h)) S
end GlobalTheory.Core.Diag
