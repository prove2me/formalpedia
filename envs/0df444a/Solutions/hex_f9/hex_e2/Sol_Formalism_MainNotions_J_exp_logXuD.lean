-- Prove2me | solution 1 for Formalism.MainNotions.J.exp_logXuD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:37:43.601198+00:00
-- url     : https://prove2.me/submissions/45b8e119-06a3-4103-bee9-0cf73ee15880

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (hT : CountTie D) (u : D.what₂.Word) :
    Real.exp (StandardLattice.logXuD D u) = (D.mem u).A.Xu := by
  obtain ⟨hT1, hT2⟩ := hT
  have hpos : 0 < (D.mem u).A.Dstar / ((D.mem u).A.duStar : ℝ) :=
    div_pos (D.mem u).A.Dstar_pos (by exact_mod_cast (D.mem u).A.duStar_pos)
  unfold StandardLattice.logXuD StandardLattice.logXu
  rw [← hT1 u, ← hT2, ← D.Dstar_eq u]
  unfold Formalism.BasicNotions.ColumnsAtT.Xu
  rw [Real.rpow_def_of_pos hpos, mul_comm]
end Formalism.MainNotions.J
