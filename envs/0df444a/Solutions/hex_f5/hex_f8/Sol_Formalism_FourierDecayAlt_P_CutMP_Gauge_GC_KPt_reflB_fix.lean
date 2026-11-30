-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.reflB_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:46:06.293837+00:00
-- url     : https://prove2.me/submissions/f9b003fd-8e1c-407d-bc37-cd3108bb44f9

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Theorems.hex_11.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
theorem _root_.solution {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} {x : Fin (2 * r + k + 1) → ℂ}
    (hx : ∀ a, herm (Hpk k r) x (Bs a) = 0) : reflB (k := k) (r := r) Bs *ᵥ x = x := by
  rw [reflB_mulVec]
  simp [hx]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
