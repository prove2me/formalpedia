-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.I1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:54:12.11829+00:00
-- url     : https://prove2.me/submissions/7328aa0e-66d5-4808-b970-13a054473231

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_3c.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_LogEx_evR_apply
import Theorems.hex_a5.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_LogEx_MF_y
import Theorems.hex_6e.hex_49.Thm_Formalism_L2_FormalSeriesBounds_LogEx_NF_J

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
    ∑ a, ev (n := 2) ![G.F] (NN G i a) * pderiv C ((1 : Fin 2), k) (G.F a) = ev (n := 2) ![pt C d 1] (NN G i k) := by
  have h := congrFun (congrFun (NF_J G (n := 1) (Jy G) (MF_y G)) i) k
  rw [Matrix.mul_apply] at h
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Jy, Matrix.of_apply, evR_apply] using h
end Formalism.L2.FormalSeriesBounds.LogEx
