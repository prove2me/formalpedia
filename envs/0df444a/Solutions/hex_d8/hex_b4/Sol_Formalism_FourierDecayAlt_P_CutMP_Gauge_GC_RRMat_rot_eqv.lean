-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.rot_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:43.824073+00:00
-- url     : https://prove2.me/submissions/65c5a7e6-9943-4d01-be8d-a86492c21d02

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_b8.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_normSq_rot
import Theorems.hex_2f.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_ann_tz
import Theorems.hex_20.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_radBase
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
theorem _root_.solution (hS : GTRRSec) (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π')
    (hsec : Bs.μsec = TheSec.theSection P.k P.r Bs.z Bs.z') (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r) (ζ : ℂ) (hζ : P.TT < Complex.normSq ζ) (φ : ℝ) :
    (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ * zc P.k P.r φ) =
      rotA P Bs φ ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c
        (NF.muZ P.k P.r Bs.μsec (ζ * Complex.exp ((φ : ℂ) * Complex.I)))) := by
  have hB := SSTr.radBase P Bs hpl
  have hS' := hS P.k P.r Bs.z Bs.z' hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1
  have hζ1 := ann_tz P Bs hpl hζ
  have hζ2 : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq (ζ * Complex.exp ((φ : ℂ) * Complex.I)) := by
    rw [normSq_rot]; exact hζ1
  have hrot := (hS'.2.2.2.2 ζ hζ1 φ).1
  rw [← hsec] at hrot
  rw [hrot]
  exact Φ.2.2.2 (c, _) (Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hB.2.1 hB.2.2.1 hB.2.2.2.2.2.1
    (q := (c, ζ * Complex.exp ((φ : ℂ) * Complex.I))) ⟨hc, hζ2⟩) _ (hS'.1 φ).1 _ (hS'.1 φ).2
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
