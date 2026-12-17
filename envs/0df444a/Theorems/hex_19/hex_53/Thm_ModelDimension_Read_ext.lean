-- Prove2me | Theorems.hex_19.hex_53.Thm_ModelDimension_Read_ext
-- name    : ModelDimension.Read.ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:26:25.521347+00:00
-- url     : https://prove2.me/theorems/195347bd-bfde-5763-b27f-fe6302efeb0b
-- title:
--   Read: ext
-- statement:
--   The Read construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L165-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L165-L225

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
noncomputable section
open ModelDimension ModelDimension.Read
variable {p : ℕ} [hp : Fact p.Prime]

theorem ModelDimension.Read.ext (T : CDVR) (hT : T.FinRes) (ι : T.Fr →+* PadicAlgCl p) (N : ℝ) (hN : 0 < N)
    (hι : ∀ x, x ≠ 0 → ‖ι x‖ = (p : ℝ) ^ (-((vV T.V x : ℝ) / N))) {σ : Type} [Finite σ] (z : σ → PadicAlgCl p) :
    ∃ (T₀ : CDVR) (j : T₀.Fr →+* PadicAlgCl p) (iT : T.Fr →+* T₀.Fr) (r : ℕ)
      (L : IntermediateField ℚ_[p] (PadicAlgCl p)), T₀.FinRes ∧ 0 < r ∧ (∀ x, j (iT x) = ι x) ∧
      (∀ x, vV T₀.V (iT x) = (r : ℤ) * vV T.V x) ∧ (∀ i, z i ∈ L) ∧ (∀ x ∈ L, x ∈ Set.range j) ∧
      ∀ x, x ≠ 0 → ‖j x‖ = (p : ℝ) ^ (-((vV T₀.V x : ℝ) / (r * N))) := by sorry
