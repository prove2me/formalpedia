-- Prove2me | Theorems.hex_13.hex_18.Thm_LateralTheory_E_QuotientFieldNonconstantLift_lqf_gamma
-- name    : LateralTheory.E.QuotientFieldNonconstantLift.lqf_gamma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:05.862132+00:00
-- url     : https://prove2.me/theorems/13182e59-9a81-5986-a7f6-1a5b5a506daf
-- title:
--   Quotient Field Nonconstant Lift: lqf gamma
-- statement:
--   The Quotient Field Nonconstant Lift construction uses the lqf gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotientFieldNonconstantLift.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotientFieldNonconstantLift.lean#L39-L46

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.QuotientFieldNonconstantLift

theorem LateralTheory.E.QuotientFieldNonconstantLift.lqf_gamma (hC : LeafCurveSmall) {Ω : Type} [Field Ω] [IsAlgClosed Ω] {C0 C1 : Scheme.{0}}
    (c0 : C0 ⟶ Sp Ω) (hc : IsCurve c0) (g : C1 ⟶ C0) (hc1 : IsCurve (g ≫ c0)) (hg : Surjective g) :
    LocallyQuasiFinite g := by sorry
