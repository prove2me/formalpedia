-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:12:36.893959+00:00
-- url     : https://prove2.me/submissions/d551aa98-31ad-4c64-b80a-c103d0b67b8f

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_bd.hex_90.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_swap__8e7cff31dd66
import Theorems.hex_f3.hex_d4.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_add
import Theorems.hex_f6.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_smul
import Theorems.hex_84.hex_9e.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_zero
import Theorems.hex_b1.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_add__8c9bd65a6b08
import Theorems.hex_3b.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550
import Theorems.hex_18.hex_50.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_zero__79cb5b5de1d6
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
theorem _root_.solution (w : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F) (x : Fin X.B.I.n → X.B.I.E)
    (hx : x ∈ WperpE X w) : Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr w v) (rv X.B.I v x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    funext i
    show hJ (X.B.I.ε v) (X.wfr w v i) (rv X.B.I v y) = 0
    rw [hJ_swap']
    have hp := X.wfr_perp w v i
    rcases hy with (⟨c, rfl⟩ | ⟨c, rfl⟩) | hz
    · rw [show hJ (X.B.I.ε v) (rv X.B.I v (X.eR c)) (X.wfr w v i) = 0 from (hp.1 c).1, star_zero]
    · rw [show hJ (X.B.I.ε v) (rv X.B.I v (X.fR c)) (X.wfr w v i) = 0 from (hp.1 c).2, star_zero]
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [show hJ (X.B.I.ε v) (rv X.B.I v (X.zR w)) (X.wfr w v i) = 0 from hp.2, star_zero]
  | zero => rw [rv_zero', wCoord_zero]
  | add x y _ _ hx hy => rw [rv_add', wCoord_add, hx, hy, add_zero]
  | smul c x _ hx => rw [rv_smul'', wCoord_smul, hx, smul_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
