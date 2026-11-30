-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.uni_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:24:56.132053+00:00
-- url     : https://prove2.me/submissions/bf52aa47-1c9b-4cb1-96f1-02412638548a

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_f1.hex_c2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_diag_mul_of_bt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {α : Type*} [LinearOrder α] {b : Fin N → α} (hb : Function.Injective b)
    {M : Matrix (Fin N) (Fin N) K} (hM : M.BlockTriangular b) (hd : ∀ i, M i i = 1)
    (hdet : IsUnit M.det) : M⁻¹.BlockTriangular b ∧ ∀ i, M⁻¹ i i = 1 := by
  haveI := M.invertibleOfIsUnitDet hdet
  have hI : M⁻¹.BlockTriangular b := Matrix.blockTriangular_inv_of_blockTriangular hM
  refine ⟨hI, fun i => ?_⟩
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) i) i
  rw [diag_mul_of_bt hb hM hI, hd, one_mul, Matrix.one_apply_eq] at h1
  exact h1
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
