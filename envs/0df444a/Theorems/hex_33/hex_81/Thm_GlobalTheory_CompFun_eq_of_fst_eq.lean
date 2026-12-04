-- Prove2me | Theorems.hex_33.hex_81.Thm_GlobalTheory_CompFun_eq_of_fst_eq
-- name    : GlobalTheory.CompFun.eq_of_fst_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:36.500209+00:00
-- url     : https://prove2.me/theorems/3381fd6b-135b-53c0-94cd-544464cc663b
-- title:
--   Comp Fun: eq of fst eq
-- statement:
--   The Comp Fun construction uses the eq of fst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L42-L62

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem

theorem GlobalTheory.CompFun.eq_of_fst_eq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]
    {Y : Scheme.{0}} (s : Y ⟶ Sp K) (pt : Y)
    (h : ∀ x : Y.residueField pt, (Spec.preimage (Y.fromSpecResidueField pt ≫ s)).hom.IsIntegralElem x →
      x ∈ (Spec.preimage (Y.fromSpecResidueField pt ≫ s)).hom.range)
    (a b : ↥(pullback s (spMap (algebraMap K F)))) (ha : pullback.fst s _ a = pt) (hb : pullback.fst s _ b = pt) :
    a = b := by sorry
