-- Prove2me | solution 1 for GlobalTheory.LogDR.StabD.dlog_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:44:09.517885+00:00
-- url     : https://prove2.me/submissions/dccdafc7-2c20-4c26-8458-c9e87f72f502

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_be.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormsDifferentialClosed
import Theorems.hex_e7.hex_2f.Thm_GlobalTheory_LogDR_StabD_dlog_mul
import Theorems.hex_ae.hex_d3.Thm_GlobalTheory_LogDR_StabD_dlog_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabD
variable {K : Type} [Field K]
namespace GlobalTheory.LogDR.StabD
theorem _root_.solution (u : Kˣ) : dlog u⁻¹ = -dlog u := by
  have h := dlog_mul u⁻¹ u
  rw [inv_mul_cancel, dlog_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm
end GlobalTheory.LogDR.StabD
