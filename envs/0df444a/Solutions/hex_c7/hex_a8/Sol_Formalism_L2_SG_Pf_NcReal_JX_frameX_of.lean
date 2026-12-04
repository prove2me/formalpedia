-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.frameX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:16.640372+00:00
-- url     : https://prove2.me/submissions/c2a38ea3-6313-495a-b740-e4a5b285e62b

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_b6.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXSig
import Theorems.hex_a0.hex_64.Thm_Formalism_L2_SG_Pf_NcReal_JX_sig_of_frame
import Theorems.hex_49.hex_b3.Thm_Formalism_L2_SG_Pf_NcReal_JX_hJ_Qm_self
import Theorems.hex_f7.hex_a9.Thm_Formalism_L2_SG_Pf_NcReal_JX_hJ_e_Qm
import Theorems.hex_dd.hex_c3.Thm_Formalism_L2_SG_Pf_NcReal_JX_e_li

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {r k : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) (hk : 1 ≤ k) {zB zB' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r zB)
    (hz' : inWb k r zB') (hT : 0 < Tz k r zB) (hT' : 0 < Tz k r zB') :
    FrameLoc ε k e (Qm e f wf z0 *ᵥ zB) (Qm e f wf z0 *ᵥ zB') (Tz k r zB) (Tz k r zB') where
  dim := by omega
  k_pos := hk
  sig := sig_of_frame hF
  e_li := e_li hF
  ee := hF.ee
  ez := hJ_e_Qm hF hz
  ez' := hJ_e_Qm hF hz'
  zz := hJ_Qm_self hF zB
  zz' := hJ_Qm_self hF zB'
  T_pos := hT
  T'_pos := hT'
end Formalism.L2.SG.Pf.NcReal.JX
