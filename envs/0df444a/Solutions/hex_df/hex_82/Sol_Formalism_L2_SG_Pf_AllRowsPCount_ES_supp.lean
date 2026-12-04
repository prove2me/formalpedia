-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.ES_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:29:27.365911+00:00
-- url     : https://prove2.me/submissions/8b1ff8d8-207a-4634-8782-aec005e80584

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_7d.hex_fa.Thm_Formalism_L2_SG_Pf_AllRowsPCount_ES_cyl_pA
import Theorems.hex_13.hex_18.Thm_Formalism_L2_SG_Pf_AllRowsPCount_sum_supp
import Theorems.hex_b7.hex_f0.Thm_Formalism_L2_SG_Pf_AllRowsPCount_ES_TS
import Theorems.hex_06.hex_c2.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Gt_supp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (k : Fin 2) (S : Set (Tup D k)) (γ : G0g D.nd) (h : (ES (cyl D k S)).coeff γ ≠ 0) :
    γ ∈ Sub (fun kv : (Σ k' : Fin 2, D.nd.PlG k') => kv.1 = k) := by
  rw [ES_TS, ES_cyl_pA] at h
  exact sum_supp _ _ (fun t => Gt_supp k t) γ h
end Formalism.L2.SG.Pf.AllRowsPCount
