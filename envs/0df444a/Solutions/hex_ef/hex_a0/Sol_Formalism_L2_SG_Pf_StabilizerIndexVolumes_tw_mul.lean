-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.tw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:38:31.375508+00:00
-- url     : https://prove2.me/submissions/ae6fd477-415f-4601-8146-63da666f6e13

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_apply
import Theorems.hex_07.hex_6e.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_mul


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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  (F : Formalism.MainNotions.S.FlagG S r T) (F' : Formalism.MainNotions.S.FlagG S r T') (L : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
variable {F F' L}
variable (F F' L)
variable {F F' L}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det) (hG : IsUnit (gramOf (gg F F')).det)
    (β γ : Matrix.GeneralLinearGroup (Fin (r + 1)) E) :
    tw F F' L hL hZ hG (β * γ) = tw F F' L hL hZ hG γ * tw F F' L hL hZ hG β := by
  ext v
  rw [LinearEquiv.mul_apply, tw_apply, tw_apply, tw_apply, sL_comp _ hG, UU_mul, Pm_mul hL,
    P'm_mul hL hZ (Matrix.isUnits_det_units _) (Matrix.isUnits_det_units _), Units.val_mul]
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
