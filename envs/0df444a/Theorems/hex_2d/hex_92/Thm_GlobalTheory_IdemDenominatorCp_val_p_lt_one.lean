-- Prove2me | Theorems.hex_2d.hex_92.Thm_GlobalTheory_IdemDenominatorCp_val_p_lt_one
-- name    : GlobalTheory.IdemDenominatorCp.val_p_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:00:13.649413+00:00
-- url     : https://prove2.me/theorems/2d928641-49a9-5cec-9927-e62c40df0a68
-- title:
--   Idem Denominator Cp: val p lt one
-- statement:
--   The Idem Denominator Cp construction uses the val p lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicDiscriminantDualBasisBound.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicDiscriminantDualBasisBound.lean#L20-L36

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_14.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBound
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open Classical
open GlobalTheory GlobalTheory.IdemDenominatorCp
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition GlobalTheory.IdemCompare

theorem GlobalTheory.IdemDenominatorCp.val_p_lt_one (p : ℕ) [hp : Fact p.Prime] :
    (𝓞_ℂ_[p]).valuation (p : ℂ_[p]) < 1 := by sorry
