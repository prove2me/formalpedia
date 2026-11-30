-- Prove2me | Theorems.hex_38.hex_37.Thm_QEC_Coding_TannerLiftedProduct_transposeVertexEquiv_verticalNeighbor
-- name    : QEC.Coding.TannerLiftedProduct.transposeVertexEquiv_verticalNeighbor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:44:17.108969+00:00
-- url     : https://prove2.me/theorems/3837003f-666a-4e94-8256-daa81f71bcbb
-- title:
--   Tanner Lifted Product: transpose Vertex Equiv vertical Neighbor
-- statement:
--   Vertical neighbours become horizontal neighbours under transposition.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L300-L310
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L300-L310

import Definitions.hex_39.hex_85.Def_QEC_Coding_ExpanderCodes_LiftedProductDuality
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
import Definitions.hex_f3.hex_cc.Def_QEC_Coding_ExpanderCodes_TannerTranspose
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u v
variable {F : Type u} {G W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
omit [Field F] [Fintype F] [DecidableEq F] [Fintype G]
    [DecidableEq G] [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] [Fintype R'] [DecidableEq R']

theorem QEC.Coding.TannerLiftedProduct.transposeVertexEquiv_verticalNeighbor
    (label targetLabel : W → G) (inverseDirection : W ≃ W)
    (hInverse : ∀ a, targetLabel (inverseDirection a) = (label a)⁻¹)
    (v : VertexIndex G) (b : W) :
    transposeVertexEquiv (verticalNeighbor label v b) =
      horizontalNeighbor targetLabel
        (transposeVertexEquiv v) (inverseDirection b) := by sorry
