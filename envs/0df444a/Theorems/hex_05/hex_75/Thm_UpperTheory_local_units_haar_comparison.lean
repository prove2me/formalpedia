-- Prove2me | Theorems.hex_05.hex_75.Thm_UpperTheory_local_units_haar_comparison
-- name    : UpperTheory.local_units_haar_comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:26.431562+00:00
-- url     : https://prove2.me/theorems/0575ba44-3404-5304-8139-537b40595c79
-- title:
--   Upper Theory: local units haar comparison
-- statement:
--   The Upper Theory construction uses the local units haar comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalUnitsHaarComparison.lean#L12-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalUnitsHaarComparison.lean#L12-L113

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_e2.hex_39.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalUnitsHaarComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny
open scoped Pointwise ENNReal
open GlobalTheory.LocTateInt

theorem UpperTheory.local_units_haar_comparison :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F), ∀ [MeasurableSpace (Fv F v ⊗[F] E)] [BorelSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E)) [m.IsAddHaarMeasure],
        ∀ (μ : Measure (idelesAt E (evFin F v))), IsNormE E v μ → ∃ c : ℝ, 0 < c ∧ ∀ f : Fv F v ⊗[F] E → ℂ, (∀ t, f t ≠ 0 → IsUnit t) →
          ∫ l : idelesAt E (evFin F v), f (compFin F E v (l.1 : AE F E)) * ((absE F E l.1 : ℝ) : ℂ) ∂μ = (c : ℂ) * ∫ s, f s ∂m := by sorry
