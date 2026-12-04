-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.image_mul_centralSection_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:16:50.265655+00:00
-- url     : https://prove2.me/submissions/1d78cff4-bab0-4550-a484-055c04d49433

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hn : 0 < n) (E : Set (normOneGL K n)) :
    (fun p : normOneGL K n × {r : ℝ // 0 < r} => (p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2) ''
        (E ×ˢ posRealUnitInterval) =
      retractOne ⁻¹' E ∩ detModule K n ⁻¹' posRealUnitInterval := by
  ext g
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hd : detModule K n ((x : AdelicGLn.AdelicGL K n) * centralSection K n s) = s := by
      rw [map_mul, (mem_normOneGL_iff_detModule).1 x.2, detModule_centralSection hn, one_mul]
    have hr : retractOne ((x : AdelicGLn.AdelicGL K n) * centralSection K n s) = x := by
      ext1
      rw [coe_retractOne, hd, mul_inv_cancel_right]
    refine ⟨?_, ?_⟩
    · show retractOne _ ∈ E
      rw [hr]
      exact hx
    · show detModule K n _ ∈ posRealUnitInterval
      rw [hd]
      exact hs
  · rintro ⟨hE, hS⟩
    refine ⟨(retractOne g, detModule K n g), ⟨hE, hS⟩, ?_⟩
    show (retractOne g : AdelicGLn.AdelicGL K n) * centralSection K n (detModule K n g) = g
    rw [coe_retractOne, inv_mul_cancel_right]
end GroundTheory.Automorphic.CuspidalSpectrum
