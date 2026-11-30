-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:46.257916+00:00
-- url     : https://prove2.me/submissions/dd2ddd3e-94b6-4b31-89a6-454358fc5ee7

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_2d.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_ev_mul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "mm" => mulB E l.succ (ho1 l hD)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {X X' : Module.End ℂ (sfData E l.succ (ho1 l hD)).V} (h : mm (aG k l) * X = X' * mm (aG k l))
    (Ψ : (sfData E l.succ (ho1 l hD)).V) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r l.succ)
    (hgD : g ∈ Dc1 l D c) {v : E} (hv : v = evP (ho1 l hD) Ψ c g X) :
    aG k l c g • v = evP (ho1 l hD) (mm (aG k l) Ψ) c g X' := by
  rw [hv, ← stp_ev_mul (ho1 l hD) (sf_aG l) Ψ hc hg hgD, h]
  rfl
end Formalism.FourierDecayAlt.P.Qx6
