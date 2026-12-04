-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.symm_frameX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:47.022528+00:00
-- url     : https://prove2.me/submissions/8cbd9f53-c074-4145-81f1-72d632cd1007

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Theorems.hex_92.hex_42.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_frame_e
import Theorems.hex_4f.hex_4f.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_x_sum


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
theorem _root_.solution {v : (VS D).V} (hv : v ∈ s.frame.fl.X) : s.lin.symm v ∈ Submodule.span D.host.E (Set.range X.eX) := by
  obtain ⟨c, hc⟩ := x_sum _ hv
  rw [← hc, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, frame_e, LinearEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
