-- Prove2me | solution 1 for GlobalTheory.CovDomGrp.Transp.besselModelTransportMatrix_inv_eq_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:03.054814+00:00
-- url     : https://prove2.me/submissions/ed0c78c5-20bf-482c-a78a-ef3faf820691

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatrices
import Theorems.hex_c3.hex_87.Thm_GlobalTheory_CovDomGrp_Transp_besselModelTransportMatrix_mul_right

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
namespace GlobalTheory.CovDomGrp.Transp
theorem _root_.solution {D : D7} (X : HidaSetting D) {θ : ℝ} (C : Choice X θ) (w : InfinitePlace D.host.E) :
    (A0 X C w)⁻¹ = (X.B.I.P (vOf X (tauOf D w)) * C.Q (tauOf D w)).submatrix (ci X) id :=
  Matrix.inv_eq_right_inv (besselModelTransportMatrix_mul_right X C w)
end GlobalTheory.CovDomGrp.Transp
