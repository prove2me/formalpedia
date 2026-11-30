-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab.radDZ_fun_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:00.929169+00:00
-- url     : https://prove2.me/submissions/fcdf4bb6-10d7-4899-a402-8aaa299390e7

import Definitions.hex_ba.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalCut
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Definitions.hex_a3.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZCompLeft
import Theorems.hex_8b.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radDZ_comp_left
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
theorem _root_.solution {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
    {T T' : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')} (hT : RadDZ P Bs T) (s : ℂ → ℂ)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s (AnnZ P Bs))
    (h : ∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (q : (Fin P.r → ℂ) × ℂ), q ∈ NF.QR P.k P.r Bs.z Bs.z' →
      NF.radR P.k P.r Bs.z Bs.z' Bs.μsec (T' Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) q =
        s q.2 • NF.radR P.k P.r Bs.z Bs.z' Bs.μsec (T Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) q) :
    RadDZ P Bs T' :=
  radDZ_comp_left hT (fun ζ => s ζ • ContinuousLinearMap.id ℝ (Wq →L[ℂ] Wp)) (hs.smul contDiffOn_const)
    fun Φ q hq => by rw [h Φ q hq]; rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
