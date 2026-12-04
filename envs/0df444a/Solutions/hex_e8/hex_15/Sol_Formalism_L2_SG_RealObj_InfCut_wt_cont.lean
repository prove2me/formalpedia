-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.wt_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:28.58019+00:00
-- url     : https://prove2.me/submissions/a7833d82-e413-439f-a4a5-f0df237102e4

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_35.hex_49.Thm_Formalism_L2_SG_RealObj_InfCut_dl_cont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u u' : D.what₂.Word) : Continuous (wt X u u') := by
  unfold wt
  refine continuous_finset_prod _ fun v _ => ?_
  have hd : Continuous (fun c : Cinf X => Matrix.diagonal (c v)) := (continuous_apply v).matrix_diagonal
  have hD : ∀ l, Continuous (fun c : Cinf X => Dl (Matrix.diagonal (c v)) l) := fun l => (dl_cont l).comp hd
  refine Continuous.mul ?_ ?_
  · unfold Gv
    exact ((((hD _).norm.pow 2).sub (continuous_const.mul ((hD _).norm.pow 2)))).pow _
  · unfold JacV modC
    exact continuous_finset_prod _ fun l _ => ((hD l).norm.pow 2).pow 2
end Formalism.L2.SG.RealObj.InfCut
