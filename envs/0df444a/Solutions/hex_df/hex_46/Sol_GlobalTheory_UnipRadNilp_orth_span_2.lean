-- Prove2me | solution 2 for GlobalTheory.UnipRadNilp.orth_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:53.026611+00:00
-- url     : https://prove2.me/submissions/5eda6b61-e595-4164-87b4-78c42f8f32bf

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
import Theorems.hex_bf.hex_cb.Thm_GlobalTheory_UnipRadNilp_hJ_add_left
import Theorems.hex_d5.hex_a9.Thm_GlobalTheory_UnipRadNilp_hJ_smul_left
import Theorems.hex_70.hex_97.Thm_P2M_GlobalTheory_UnipRadNilp_hJ_zero_left__8b1e14e8e84e
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_08.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_add_left
import Theorems.hex_75.hex_fa.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_smul_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnipRadNilp
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}
namespace GlobalTheory.UnipRadNilp
theorem _root_.solution (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (b : ℕ) (w : Fin n → ℂ)
    (hw : ∀ c : Fin r, c.1 < b → hJ ε (e c) w = 0) : ∀ v ∈ spanLt e b, hJ ε v w = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    exact hw c hc
  | zero => exact hJ_zero_left' ε w
  | add x y _ _ hx hy => rw [hJ_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [hJ_smul_left, hx, mul_zero]
end GlobalTheory.UnipRadNilp
