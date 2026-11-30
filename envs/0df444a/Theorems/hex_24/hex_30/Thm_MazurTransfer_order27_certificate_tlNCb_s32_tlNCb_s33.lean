-- Prove2me | Theorems.hex_24.hex_30.Thm_MazurTransfer_order27_certificate_tlNCb_s32_tlNCb_s33
-- name    : MazurTransfer.order27_certificate_tlNCb_s32_tlNCb_s33
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T13:22:59.931862+00:00
-- url     : https://prove2.me/theorems/24303a58-df8e-445f-96b7-9b1e7ea7f5ac
-- title:
--   Order-27 polynomial reduction certificate: tlNCb_s32_tlNCb_s33
-- statement:
--   This theorem packages the complete polynomial equalities specified below for rational values of the family parameter and the indicated coordinate. Each equality retains its stated vanishing-polynomial hypothesis, if any; every coefficient is fixed by the imported literal data. These are equality certificates modulo the trisection or kernel-cubic equation, not existence assertions. The named downstream consumer is the construction of the third rational hauptmodul leg in the unconditional order-27 exclusion. Formalization note: the package is precisely the conjunction of the fully quantified original tlNCb_s32, tlNCb_s33 identities in NumeratorCubeSteps32To35.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c: MazurTorsion/Kubert/OrderTwentySevenLegStagesA/NumeratorCubeSteps32To35.lean, tlNCb_s32, tlNCb_s33. Complete original proof commands and Apache-2.0 header retained. Quantified statements assembled from Lean signature AST ranges.

import Mathlib
import Definitions.hex_f0.hex_09.Def_MazurTransfer_OrderTwentySevenLegs
import Definitions.hex_06.hex_0d.Def_MazurTransfer_OrderTwentySevenTrisectionData
import Definitions.hex_0b.hex_03.Def_MazurTransfer_OrderTwentySevenPolynomialData0
import Definitions.hex_bb.hex_bf.Def_MazurTransfer_OrderTwentySevenPolynomialData1
import Definitions.hex_3d.hex_44.Def_MazurTransfer_OrderTwentySevenPolynomialData2
import Definitions.hex_54.hex_32.Def_MazurTransfer_OrderTwentySevenPolynomialData3
import Definitions.hex_b3.hex_34.Def_MazurTransfer_OrderTwentySevenPolynomialData4
import Definitions.hex_58.hex_c3.Def_MazurTransfer_OrderTwentySevenPolynomialData5

open MazurTorsion.Kubert

theorem MazurTransfer.order27_certificate_tlNCb_s32_tlNCb_s33 :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c3 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      (((tlNCbP32c0 f ξ + tlNCbP32c1 f ξ) + (tlNCbP32c2 f ξ + tlNCbP32c3 f ξ)) +
        ((tlNCbP32c4 f ξ + tlNCbP32c5 f ξ) + (tlNCbP32c6 f ξ + tlNCbP32c7 f ξ))) +
        (((tlNCbP32c8 f ξ + tlNCbP32c9 f ξ) + (tlNCbP32c10 f ξ + tlNCbP32c11 f ξ)) +
        ((tlNCbP32c12 f ξ + tlNCbP32c13 f ξ) + (tlNCbP32c14 f ξ + tlNCbP32c15 f ξ))))
  ∧ (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c4 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      ((((tlNCbP33c0 f ξ + tlNCbP33c1 f ξ) + (tlNCbP33c2 f ξ + tlNCbP33c3 f ξ)) +
        ((tlNCbP33c4 f ξ + tlNCbP33c5 f ξ) + (tlNCbP33c6 f ξ + tlNCbP33c7 f ξ))) +
        (((tlNCbP33c8 f ξ + tlNCbP33c9 f ξ) + (tlNCbP33c10 f ξ + tlNCbP33c11 f ξ)) +
        ((tlNCbP33c12 f ξ + tlNCbP33c13 f ξ) + (tlNCbP33c14 f ξ + tlNCbP33c15 f ξ)))) +
        tlNCbP33c16 f ξ) := by sorry
