-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.invar2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:08:37.385858+00:00
-- url     : https://prove2.me/submissions/b6bd806e-3d03-47e5-9336-ff067eedc625

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_c4.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_single
import Theorems.hex_fd.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_LogEx_invar
import Theorems.hex_57.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_swap
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
namespace Formalism.L2.FormalSeriesBounds.LogEx
theorem _root_.solution (i k : Fin d) :
    ev (n := 2) ![G.F] (Mm G i k) =
      ∑ l, pderiv C ((0 : Fin 2), l) (G.F i) * ev (n := 2) ![pt C d 0] (Mm G l k) := by
  have h := congrArg (ev (n := 2) (![pt C d 1, pt C d 0] : Fin 2 → Pt C 2 d)) (invar G i k)
  rw [eval_eval_single (z0_1 G.F G.const) (z0_pp 1 0) (a' := G.F) (fun j => G.comm j), ev_sum (z0_pp 1 0)] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ev_mul (z0_pp 1 0), pderiv_swap G i l,
    eval_eval_single (z0_1 (pt C d 1) (coordinate_point_constantCoeff 1)) (z0_pp 1 0) (a' := pt C d 0) (fun j => ev_X (z0_pp 1 0) 1 j)]
end Formalism.L2.FormalSeriesBounds.LogEx
