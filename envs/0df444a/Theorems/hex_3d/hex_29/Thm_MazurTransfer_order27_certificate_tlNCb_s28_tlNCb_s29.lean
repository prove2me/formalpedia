-- Prove2me | Theorems.hex_3d.hex_29.Thm_MazurTransfer_order27_certificate_tlNCb_s28_tlNCb_s29
-- name    : MazurTransfer.order27_certificate_tlNCb_s28_tlNCb_s29
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T13:22:49.028416+00:00
-- url     : https://prove2.me/theorems/3d29bb52-e4a7-408f-85a9-b0ca7fc6fb39
-- title:
--   Order-27 polynomial reduction certificate: tlNCb_s28_tlNCb_s29
-- statement:
--   This theorem packages the complete polynomial equalities specified below for rational values of the family parameter and the indicated coordinate. Each equality retains its stated vanishing-polynomial hypothesis, if any; every coefficient is fixed by the imported literal data. These are equality certificates modulo the trisection or kernel-cubic equation, not existence assertions. The named downstream consumer is the construction of the third rational hauptmodul leg in the unconditional order-27 exclusion. Formalization note: the package is precisely the conjunction of the fully quantified original tlNCb_s28, tlNCb_s29 identities in NumeratorCubeSteps24To31.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c: MazurTorsion/Kubert/OrderTwentySevenLegStagesA/NumeratorCubeSteps24To31.lean, tlNCb_s28, tlNCb_s29. Complete original proof commands and Apache-2.0 header retained. Quantified statements assembled from Lean signature AST ranges.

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

theorem MazurTransfer.order27_certificate_tlNCb_s28_tlNCb_s29 :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP2c10 f ξ + tlNSqP2c11 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      ((((tlNCbP28c0 f ξ + tlNCbP28c1 f ξ) + (tlNCbP28c2 f ξ + tlNCbP28c3 f ξ)) +
        ((tlNCbP28c4 f ξ + tlNCbP28c5 f ξ) + (tlNCbP28c6 f ξ + tlNCbP28c7 f ξ))) +
        (((tlNCbP28c8 f ξ + tlNCbP28c9 f ξ) + (tlNCbP28c10 f ξ + tlNCbP28c11 f ξ)) +
        ((tlNCbP28c12 f ξ + tlNCbP28c13 f ξ) + (tlNCbP28c14 f ξ + tlNCbP28c15 f ξ)))) +
        ((tlNCbP28c16 f ξ + tlNCbP28c17 f ξ) + tlNCbP28c18 f ξ))
  ∧ (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c0 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      (((tlNCbP29c0 f ξ + tlNCbP29c1 f ξ) + (tlNCbP29c2 f ξ + tlNCbP29c3 f ξ)) +
        ((tlNCbP29c4 f ξ + tlNCbP29c5 f ξ) + (tlNCbP29c6 f ξ + tlNCbP29c7 f ξ))) +
        ((tlNCbP29c8 f ξ + tlNCbP29c9 f ξ) + tlNCbP29c10 f ξ)) := by sorry
