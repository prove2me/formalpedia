-- Prove2me | Theorems.hex_02.hex_df.Thm_GlobalTheory_Proof_existsUnique_haar_subgroup_quotient_integral_formula_quotientFormula_smul
-- name    : GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.quotientFormula_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:33.7266+00:00
-- url     : https://prove2.me/theorems/02dfdafa-f7c0-44da-83f5-b9873d266403
-- title:
--   exists Unique haar subgroup quotient integral formula: quotient Formula smul
-- statement:
--   The exists Unique haar subgroup quotient integral formula construction uses the quotient Formula smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L22-L30

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_84.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosetsStatement
import Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarSubgroupQuotientIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)

theorem GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.quotientFormula_smul [MeasurableSpace (G ⧸ H)] (c : ℝ≥0) (dg : Measure G)
    (ν : Measure H) [ν.IsMulLeftInvariant] [(c • ν).IsMulLeftInvariant] (μ : Measure (G ⧸ H))
    (h : QuotientFormula H dg ν μ) : QuotientFormula H (c • dg) (c • ν) μ := by sorry
