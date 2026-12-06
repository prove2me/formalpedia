-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.Rd_famOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:37.894523+00:00
-- url     : https://prove2.me/submissions/855e6b1e-3855-4b41-83c9-36f23c262439

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_c4.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_eq
import Theorems.hex_bb.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgR_famOf
import Theorems.hex_48.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sg_off
import Theorems.hex_60.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgw_famOf
import Theorems.hex_b6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sum_SOf
import Theorems.hex_84.hex_11.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_ramIdx_pos__3b21bd58e338
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (hm : D.R.m = m) (u : D.what₂.Word) :
    (famOf L m A).Rd u = ∑ w ∈ L.supp, 2 * SizeData₂.lwP w * Int.fract (DV.ur D w (L.sg u w)) := by
  show ∑ z ∈ SOf L, 2 * LChain2.lE z * ((famOf L m A).sgw u z - (famOf L m A).sgR u z) = _
  have h := sum_SOf L (fun w => 2 * SizeData₂.lwP w * Int.fract (DV.ur D w (L.sg u w)))
    (fun w hw => by rw [sg_off L u hw]; simp [DV.ur])
  rw [← h]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [sgw_famOf L m A hm, sgR_famOf, lE_eq]
  have he := (ramIdx_pos' (plB D z)).ne'
  unfold Int.fract DV.ur
  field_simp
