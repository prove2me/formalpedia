-- Prove2me | Theorems.hex_19.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_hasDerivAt_pair
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.hasDerivAt_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:24:06.782635+00:00
-- url     : https://prove2.me/theorems/19f848f9-5be6-5e75-84aa-85b45bdf2b91
-- title:
--   RRMat: has Deriv At pair
-- statement:
--   The RRMat construction uses the has Deriv At pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L126-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L126-L137

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.hasDerivAt_pair (hC : GTRRCentre) (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (x : (Fin P.r → ℂ) × Q.Mx P.k P.r)
    (hx : x ∈ Q.DomR P.k P.r Bs.z Bs.z') (E : Wq →L[ℂ] Wp) (w : ℂ) :
    HasDerivAt (fun φ : ℝ => w * inner ℂ (B.hsVec E) (B.hsVec ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 (x.2 * zc P.k P.r φ))))
      (w * (Complex.I * inner ℂ (B.hsVec E) (B.hsVec (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
          Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
            ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1) x.2)))) 0 := by sorry
