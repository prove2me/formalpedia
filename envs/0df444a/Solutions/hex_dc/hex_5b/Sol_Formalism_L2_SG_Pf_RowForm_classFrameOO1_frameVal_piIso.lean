-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.classFrameOO1_frameVal_piIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:22.923568+00:00
-- url     : https://prove2.me/submissions/02159a37-9337-4c09-9e1f-7bf14b5c6fbd

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_97.hex_a8.Thm_Formalism_L2_SG_Pf_RowForm_classFrameOO1_piIso_coe
import Theorems.hex_0b.hex_64.Thm_Formalism_L2_SG_Pf_RowForm_classFrameOO1_piIso_symm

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (h h' : X.B.I.Ginf) (hh : h ∈ X.SinfU u) (hh' : h' ∈ X.SinfU u')
    (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    frameVal X Y u u' vR i0 i0' νq (Formalism.L2.SG.RealObj.InfCut.piIso X u h hh)
      (Formalism.L2.SG.RealObj.InfCut.piIso X u' h' hh') s = dVal X Y u u' vR i0 i0' νq h h' s := by
  unfold frameVal dVal
  rw [classFrameOO1_piIso_coe, classFrameOO1_piIso_symm]
end Formalism.L2.SG.Pf.RowForm
