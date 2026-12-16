-- Prove2me | Theorems.hex_2f.hex_3b.Thm_GlobalTheory_CechPer_clm_eq_sum_single_smul_proj
-- name    : GlobalTheory.CechPer.clm_eq_sum_single_smul_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:35:53.833226+00:00
-- url     : https://prove2.me/theorems/2f3bfd2c-a0a5-5f3c-beae-f2b91c2f049c
-- title:
--   Cech Per: clm eq sum single smul proj
-- statement:
--   The Cech Per construction uses the clm eq sum single smul proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedAlgebraicFormFderivUniformised.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedAlgebraicFormFderivUniformised.lean#L20-L24

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_c9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrameStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelianStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
import Definitions.hex_83.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedAlgebraicFormFderivUniformised
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.clm_eq_sum_single_smul_proj {g : ℕ} (f : (Fin g → ℂ) →L[ℂ] ℂ) :
    f = ∑ a, f (Pi.single a 1) • (ContinuousLinearMap.proj a : (Fin g → ℂ) →L[ℂ] ℂ) := by sorry
