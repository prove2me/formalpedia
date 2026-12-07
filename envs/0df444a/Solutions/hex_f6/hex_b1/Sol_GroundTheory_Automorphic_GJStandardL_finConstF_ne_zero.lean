-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.finConstF_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:29.059876+00:00
-- url     : https://prove2.me/submissions/92134122-5f44-47f9-a96b-232f57dff27e

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Theorems.hex_77.hex_b2.Thm_GroundTheory_Automorphic_GJStandardL_isCompact_integralMatrices
import Theorems.hex_55.hex_48.Thm_GroundTheory_Automorphic_RestrictedAddHaar_measureReal_setOf_forall_mem_pos
import Theorems.hex_fe.hex_ba.Thm_GroundTheory_Automorphic_RestrictedHaar_measureReal_setOf_forall_mem_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution : finConstF K n ≠ 0 := by
  refine mul_ne_zero (RestrictedAddHaar.measureReal_setOf_forall_mem_pos
    (G := fun v : HeightOneSpectrum (𝓞 K) ↦ Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (fun v ↦ (integralMatrices (v.adicCompletion K) n).toAddSubgroup)
    (fact_isOpen_integralMatrices (K := K) (n := n)).out isCompact_integralMatrices _).ne'
    (Finset.prod_ne_zero_iff.2 fun v _ ↦ inv_ne_zero (ENNReal.toReal_pos (matVol_ne_zero v)
      (matVol_ne_top v)).ne')
end GroundTheory.Automorphic.GJStandardL
