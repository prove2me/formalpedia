-- Prove2me | Theorems.hex_2f.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_fn
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_fn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:10.444161+00:00
-- url     : https://prove2.me/theorems/2f082aef-c808-53f7-b534-ce6c18fb638c
-- title:
--   SSC: vl fn
-- statement:
--   The SSC construction uses the vl fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSConst.lean#L107-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSConst.lean#L107-L128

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.vl_fn (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) [FiniteDimensional ℂ Wp]
    (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (hH : GTHyp P Bs X d)
    (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (ρ : M.Ty P)
    (q : MA.Qp P.r P.TT) :
    vl P Bs e (d.L.ζ.1 Φ) ρ q = q.1.2 * vl P Bs e Φ ρ q ∧
    vl P Bs e (d.L.ζb.1 Φ) ρ q = star q.1.2 * vl P Bs e Φ ρ q ∧
    vl P Bs e (d.L.GGi.1 Φ) ρ q = ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * vl P Bs e Φ ρ q := by sorry
