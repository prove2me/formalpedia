-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition.pi_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:25:06.185161+00:00
-- url     : https://prove2.me/submissions/6865ab4d-4c18-427c-ae0a-a99fe6a90dd7

import Mathlib
import Definitions.hex_11.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DecompPhaseCOf
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Theorems.hex_cb.hex_3a.Thm_Formalism_L2_SG_RealObj_InfCut_hsetU_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
theorem _root_.solution (w : D.what₂.Word) {n a h : X.B.I.Ginf} (hn : n ∈ X.NinfU w) (ha : a ∈ Formalism.L2.SG.RealObj.HsetU X w)
    (hh : h ∈ X.SinfU w) : X.piU w (a * h) = (X.piU w (n * a)).comp (X.piU w h) := by
  have hnS : n ∈ X.SinfU w := fun v => (hn v).1
  have haS := Formalism.L2.SG.RealObj.InfCut.hsetU_sub X w ha
  rw [(X.piU_rep w).2.1 a haS h hh, (X.piU_rep w).2.1 n hnS a haS, (X.piU_rep w).2.2.2.1 n hn, one_mul]
  rfl
end Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
