-- Prove2me | Theorems.hex_24.hex_75.Thm_P2M_GlobalTheory_FrameDeg_finrank_eq_two_mul_nPl__822a5d24b258
-- name    : P2M_GlobalTheory_FrameDeg_finrank_eq_two_mul_nPl__822a5d24b258
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:52:58.155468+00:00
-- url     : https://prove2.me/theorems/24755b92-697c-5f8e-b745-539e8bbe8226
-- title:
--   P2 M Global Theory Frame Deg finrank eq two mul n Pl  822a5d24b258: P2 M Global Theory Frame Deg finrank eq two mul n Pl  822a5d24b258
-- statement:
--   The P2 M Global Theory Frame Deg finrank eq two mul n Pl  822a5d24b258 construction uses the P2 M Global Theory Frame Deg finrank eq two mul n Pl  822a5d24b258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeDegreeEqNegLogFrameHeight.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeDegreeEqNegLogFrameHeight.lean#L93-L96

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeDegreeEqNegLogFrameHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.FrameDeg

theorem P2M_GlobalTheory_FrameDeg_finrank_eq_two_mul_nPl__822a5d24b258 {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] :
    Module.finrank ℚ K = 2 * Formalism.HN.nPl K := by sorry

alias «GlobalTheory».«FrameDeg».«finrank_eq_two_mul_nPl'» := P2M_GlobalTheory_FrameDeg_finrank_eq_two_mul_nPl__822a5d24b258
