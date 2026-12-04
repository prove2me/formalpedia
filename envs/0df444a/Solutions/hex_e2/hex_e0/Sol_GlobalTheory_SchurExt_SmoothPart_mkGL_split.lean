-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.mkGL_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:06.133608+00:00
-- url     : https://prove2.me/submissions/5cffba14-e00c-4668-8980-57fa64c24d87

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_79.Thm_GlobalTheory_SchurExt_coe_mkGL
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution {k : ℕ} (N : Matrix (Fin k) (Fin k) (Ad E)) (h : IsUnit N.det) :
    mkGL N = infGL E k (mkGL (N.map (pInf E))) * finGL E k (mkGL (N.map (pFin E))) := by
  have hi : IsUnit (N.map (pInf E)).det := by rw [show (N.map _).det = _ from (RingHom.map_det _ N).symm]; exact h.map _
  have hf : IsUnit (N.map (pFin E)).det := by rw [show (N.map _).det = _ from (RingHom.map_det _ N).symm]; exact h.map _
  refine ga_ext ?_ ?_
  · rw [map_mul, pInf_infGL, pInf_finGL, mul_one]
    apply Units.ext
    change (mkGL N : Matrix (Fin k) (Fin k) (Ad E)).map (pInf E) = _
    rw [coe_mkGL h, coe_mkGL hi]
  · rw [map_mul, pFin_infGL, pFin_finGL, one_mul]
    apply Units.ext
    change (mkGL N : Matrix (Fin k) (Fin k) (Ad E)).map (pFin E) = _
    rw [coe_mkGL h, coe_mkGL hf]
end GlobalTheory.SchurExt.SmoothPart
