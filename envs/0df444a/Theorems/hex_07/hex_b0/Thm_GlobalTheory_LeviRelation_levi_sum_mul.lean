-- Prove2me | Theorems.hex_07.hex_b0.Thm_GlobalTheory_LeviRelation_levi_sum_mul
-- name    : GlobalTheory.LeviRelation.levi_sum_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:35:26.148406+00:00
-- url     : https://prove2.me/theorems/07b09ef3-1177-5b4b-8bb8-70dcd80c7370
-- title:
--   Levi Relation: levi sum mul
-- statement:
--   The Levi Relation construction uses the levi sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L51-L65

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.CxPts
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviRelation

theorem GlobalTheory.LeviRelation.levi_sum_mul {ι κ : Type} [Fintype κ] (s : Finset ι) (c : ι → ℝ) (ψ : ι → (κ → ℂ) → ℝ)
    {y : κ → ℂ} (hψ : ∀ i ∈ s, ContDiffAt ℝ 2 (ψ i) y) (w : κ → ℂ) :
    levi (fun v => ∑ i ∈ s, c i * ψ i v) y w = ∑ i ∈ s, c i * levi (ψ i) y w := by sorry
