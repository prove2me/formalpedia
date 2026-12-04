-- Prove2me | Theorems.hex_03.hex_43.Thm_GlobalTheory_CovDomGrp_Transp_besselModelTransportMatrix_conj_realPoint
-- name    : GlobalTheory.CovDomGrp.Transp.besselModelTransportMatrix_conj_realPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:16:19.377277+00:00
-- url     : https://prove2.me/theorems/0343e3bb-72dc-5ad1-a5b9-ce001c37b19f
-- title:
--   Transp: bessel Model Transport Matrix conj real Point
-- statement:
--   The Transp construction uses the bessel Model Transport Matrix conj real Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelTransportConjPlaceMatrices.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelTransportConjPlaceMatrices.lean#L24-L33

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovDomGrp GlobalTheory.CovDomGrp.Transp

theorem GlobalTheory.CovDomGrp.Transp.besselModelTransportMatrix_conj_realPoint {D : D7} (X : HidaSetting D) {θ : ℝ} (C : Choice X θ) (s : X.B.I.Ginf) (w : InfinitePlace D.host.E) :
    A0 X C w * ((X.B.I.P (vOf X (tauOf D w)) * uMat (s (vOf X (tauOf D w))) * (X.B.I.P (vOf X (tauOf D w)))⁻¹).submatrix (ci X) (ci X))
      * (A0 X C w)⁻¹ = Formalism.L2.SG.RealObj.trG (C.Q (tauOf D w)) (C.Qi (tauOf D w)) (s (vOf X (tauOf D w))) := by sorry
