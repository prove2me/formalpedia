-- Prove2me | Theorems.hex_3f.hex_ec.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPhaseCuspNumerator_constant
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalPhaseCuspNumerator_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:13:48.953204+00:00
-- url     : https://prove2.me/theorems/3fecdad3-fc08-4ba4-a790-814704a95d23
-- title:
--   Tanner Lifted Product: lps Original Phase Cusp Numerator constant
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Phase Cusp Numerator constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCosetCuspSeries.lean#L40-L47
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCosetCuspSeries.lean#L40-L47

import Definitions.hex_a7.hex_41.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspPhaseResidue
import Definitions.hex_2f.hex_db.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspSeriesReduction
import Definitions.hex_7b.hex_64.Def_QEC_Coding_ExpanderCodes_LPSOriginalCosetCuspSeries
set_option autoImplicit false
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] lpsOriginalLevelPhaseResidue_field

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalPhaseCuspNumerator_constant
    (R : Type*) [CommRing R] (N m : ℕ) (hm : m ≠ 0) (ζ : R) :
    PowerSeries.constantCoeff (lpsOriginalPhaseCuspNumerator R N m hm ζ) =
      ζ^(N-1) := by sorry
