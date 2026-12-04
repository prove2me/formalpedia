-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_composition_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:43:13.531166+00:00
-- url     : https://prove2.me/submissions/fdee6832-2286-4e86-a48d-ccfe683cce13

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Theorems.hex_16.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_dcomp_opOrder
import Theorems.hex_81.hex_17.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_opAdj_dcomp
import Theorems.hex_44.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_comp_bound_loc
import Theorems.hex_80.hex_45.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_niceAll_ap
import Theorems.hex_41.hex_20.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_clm
import Theorems.hex_9f.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_apply
import Theorems.hex_3c.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_clm
import Theorems.hex_d0.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutSE_opApply_dcomp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a4.hex_51.Thm_Formalism_FourierDecayAlt_TL_PT_coef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Comp0
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSComp0 := by
  intro Wp Wq _ _ _ _ _ _ k r D T0 Θ hT0 hΘ
  obtain ⟨_, hc0, hca0, heq0, hb0⟩ := hT0
  obtain ⟨hS, hC, hP, hN⟩ := hΘ
  have hord : B.opOrder (dcomp T0 Θ) = B.opOrder Θ := dcomp_opOrder T0 Θ
  have hfun : ∀ F : B.Mat k r → (Wq →L[ℂ] Wp),
      B.opApply (dcomp T0 Θ) F = fun g => T0.coef g (B.opApply Θ F g) := fun F => funext (opApply_dcomp T0 Θ F)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    obtain ⟨h1, h2⟩ := hS T hT
    exact ⟨CutBP.ckOn_apply (CutBP.ckOn_clm CutBP.lcomp hc0) h1, CutBP.ckOn_apply (CutBP.ckOn_clm CutBP.lcomp h2) hca0⟩
  · intro p hp f hf g hg
    have hf' : B.CkOn (B.opOrder Θ : ℕ∞) (B.GV k r) f := by rwa [hord] at hf
    rw [hfun, hfun]
    show T0.coef g (B.opApply Θ (B.rho D p f) g) = B.rho D p (fun g => T0.coef g (B.opApply Θ f g)) g
    rw [hC p hp f hf' g hg]
    exact heq0 p hp g hg _
  · intro ε hε
    obtain ⟨dΘ, hdΘ, hPΘ⟩ := hP ε hε
    obtain ⟨C0, d0, hd0, hb⟩ := hb0 ε hε (B.opOrder Θ + 5)
    refine ⟨d0 + dΘ, add_nonneg hd0 hdΘ, ?_⟩
    rw [hord]
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    obtain ⟨CT, hCT⟩ := hPΘ T hT
    obtain ⟨hsT, hsaT⟩ := hS T hT
    refine ⟨2 ^ (B.opOrder Θ + 5) * ‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * max C0 0 * max CT 0,
      fun u v hu hv hl g hg hgε => ⟨?_, ?_⟩⟩
    · exact comp_bound_loc D hc0 hsT _ hε C0 CT d0 dΘ
        (fun u v hu hv hl g hg hgε => (hb u v hu hv hl g hg hgε).1)
        (fun u v hu hv hl g hg hgε => (hCT u v hu hv hl g hg hgε).1) u v hu hv hl g hg hgε
    · have h := comp_bound_loc D hsaT hca0 _ hε CT C0 dΘ d0
        (fun u v hu hv hl g hg hgε => (hCT u v hu hv hl g hg hgε).2)
        (fun u v hu hv hl g hg hgε => (hb u v hu hv hl g hg hgε).2) u v hu hv hl g hg hgε
      calc _ ≤ _ := h
        _ = _ := by rw [add_comm dΘ d0]; ring
  · intro F hF
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact niceAll_ap D hc0 (fun ε hε m => by
        obtain ⟨C, d, _, h⟩ := hb0 ε hε m
        exact ⟨C, d, fun u v hu hv hl g hg hgε => (h u v hu hv hl g hg hgε).1⟩) (hN F hF).1
    · rw [opAdj_dcomp]
      exact (hN _ (niceAll_ap D hca0 (fun ε hε m => by
        obtain ⟨C, d, _, h⟩ := hb0 ε hε m
        exact ⟨C, d, fun u v hu hv hl g hg hgε => (h u v hu hv hl g hg hgε).2⟩) hF)).2
end Formalism.FourierDecayAlt.P.CutSE
