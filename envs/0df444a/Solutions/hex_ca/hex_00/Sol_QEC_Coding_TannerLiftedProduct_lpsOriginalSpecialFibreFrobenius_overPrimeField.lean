-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreFrobenius_overPrimeField
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:20:42.196243+00:00
-- url     : https://prove2.me/submissions/5ec3db6d-0a64-49fc-950c-0a424cd3b1be

import Definitions.hex_a7.hex_d9.Def_QEC_Coding_AlgebraicGeometry_Schemes_AbsoluteFrobenius
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
import Definitions.hex_0a.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialFibreFrobenius
import Theorems.hex_0e.hex_03.Thm_QEC_Coding_AlgebraicGeometry_SchemeFrobenius_absoluteFrobenius_overPrimeField


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
open QEC.Coding.AlgebraicGeometry.SchemeFrobenius
variable (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : 0<N)
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    lpsOriginalSpecialFibreFrobenius p N hN ≫ lpsOriginalSpecialFibreToPrimeField p N hN =
      lpsOriginalSpecialFibreToPrimeField p N hN :=
  absoluteFrobenius_overPrimeField p _ (lpsOriginalSpecialFibreToPrimeField p N hN)
end QEC.Coding.TannerLiftedProduct
