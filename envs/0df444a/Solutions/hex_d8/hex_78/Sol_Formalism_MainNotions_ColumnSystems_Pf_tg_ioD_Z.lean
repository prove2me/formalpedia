-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_ioD_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:09.406679+00:00
-- url     : https://prove2.me/submissions/c787c6ba-f74d-4a2b-ab6e-5153977b049d

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Theorems.hex_42.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sl_Z
import Theorems.hex_c5.hex_65.Thm_Formalism_MainNotions_ColumnSystems_Pf_sv_Z


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (l : Fin (X.seg C0 CE1 CE2 j).t) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t (Fin.castSucc l))) =
      MvPolynomial.X ((topOdd X j (uTop (X.seg C0 CE1 CE2 j) l), true), 0) ^
        (X.seg C0 CE1 CE2 j).P X.p (uTop (X.seg C0 CE1 CE2 j) l) := by
  have h := MvPolynomial.aeval_X (R := KK O) (fun v => (MvPolynomial.X (symVar C0 CE1 CE2 X j v) : RHH O X) ^
    symLev X.p C0 CE1 CE2 X j v) (Sum.inr (Fin.castSucc l, false))
  rw [sv_Z, sl_Z] at h
  exact h
end Formalism.MainNotions.ColumnSystems.Pf
