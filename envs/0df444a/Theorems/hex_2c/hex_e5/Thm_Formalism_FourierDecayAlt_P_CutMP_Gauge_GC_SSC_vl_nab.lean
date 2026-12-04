-- Prove2me | Theorems.hex_2c.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_nab
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_nab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:40.593971+00:00
-- url     : https://prove2.me/theorems/2ce56b6b-bb06-5d01-8f30-0bb3c7c37308
-- title:
--   SSC: vl nab
-- statement:
--   The SSC construction uses the vl nab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSConst.lean#L130-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSConst.lean#L130-L149

import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_nab (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
    (hn : NabF P Bs d e) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (ρ : M.Ty P) (q : MA.Qp P.r P.TT) :
    vl P Bs e (d.L.nab.1 Φ) ρ q = (dzQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
        (M.aC P ρ : ℂ) * (star q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q)) ∧
    vl P Bs e (d.L.nabs.1 Φ) ρ q = -(dzbQ P (trR P Bs e Φ ρ) : MA.Qp P.r P.TT → ℂ) q +
        (M.aC P ρ : ℂ) * (q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q)) := by sorry
