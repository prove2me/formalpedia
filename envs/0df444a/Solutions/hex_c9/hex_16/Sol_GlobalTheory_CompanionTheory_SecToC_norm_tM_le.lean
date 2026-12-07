-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecToC.norm_tM_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:13.579228+00:00
-- url     : https://prove2.me/submissions/af4176fb-8359-4f33-aba3-22fc6585b360

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
import Theorems.hex_3d.hex_30.Thm_GlobalTheory_CompanionTheory_SecToC_norm_rM_le
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B
namespace GlobalTheory.CompanionTheory.SecToC
theorem _root_.solution (m : Matrix (Fin 3) (Fin 3) ℂ) (hm : ∀ i j, ‖m i j‖ ≤ 1) (p : E5) :
    ‖tM m p‖ ≤ 3 * ‖p‖ := by
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  refine max_le ?_ ?_
  · exact (norm_rM_le m hm p.1).trans (by linarith)
  · show ‖p.2‖ ≤ _
    linarith [norm_nonneg p]
end GlobalTheory.CompanionTheory.SecToC
