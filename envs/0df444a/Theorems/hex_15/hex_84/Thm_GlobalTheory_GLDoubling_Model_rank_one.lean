-- Prove2me | Theorems.hex_15.hex_84.Thm_GlobalTheory_GLDoubling_Model_rank_one
-- name    : GlobalTheory.GLDoubling.Model.rank_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:22.400983+00:00
-- url     : https://prove2.me/theorems/1584af48-c27b-5cdf-9452-abd87ebbd7ea
-- title:
--   Model: rank one
-- statement:
--   The Model construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L69-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L69-L151

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling Formalism.UG GlobalTheory.GLDoubling
open scoped NNReal Pointwise
open GlobalTheory GlobalTheory.GLDoubling GlobalTheory.GLDoubling.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GLDoubling.Model.rank_one [MeasurableSpace (GL (Fin 1) k)] [BorelSpace (GL (Fin 1) k)]
    (μ : Measure (GL (Fin 1) k)) [μ.IsHaarMeasure] (hμ : μ (KO k (Fin 1)) = 1)
    (π : Representation ℂ (GL (Fin 1) k) V) (α : Fin 1 → ℂˣ) (hπ : HasSatake π α)
    (ω : GL (Fin 1) k → ℂ) (hω : IsZonal π (KO k (Fin 1)) ω) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re →
      Integrable (fun g => sphSection k (Fin 1) s (io k (Fin 1) (g, 1)) * ω g) μ ∧
      ∫ g, sphSection k (Fin 1) s (io k (Fin 1) (g, 1)) * ω g ∂μ =
        lFactor (resCard k) α (s + 1 / 2) * lFactor (resCard k) α⁻¹ (s + 1 / 2) *
          invNormFactor (resCard k) 1 s := by sorry
