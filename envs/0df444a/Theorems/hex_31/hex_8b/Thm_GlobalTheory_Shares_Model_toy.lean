-- Prove2me | Theorems.hex_31.hex_8b.Thm_GlobalTheory_Shares_Model_toy
-- name    : GlobalTheory.Shares.Model.toy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:44:32.10423+00:00
-- url     : https://prove2.me/theorems/318b9c6c-4c75-5ca4-b395-165db7a0cd58
-- title:
--   Model: toy
-- statement:
--   The Model construction uses the toy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L446-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L446-L455

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
variable {K : Type} [Field K] (σ : K →+* ℂ)

theorem GlobalTheory.Shares.Model.toy (σ : B₀.KO →+* ℂ) (T : ℕ) (hT : WeightFamilies.dimY D j ≤ T) :
    AnFacts (exampleEvaluation X₀ hj σ) (toyW hj) (fun p => if p.1 = p.2 then 1 else 0) (wscalar D j (2 * T) (even_two_mul T))
      (wscalar D j 0 Even.zero) T ⊤ (fun _ : Fin 1 => (Pi.single 0 1 : Fin (WeightFamilies.dimY D j + 1) → ℂ)) := by sorry
