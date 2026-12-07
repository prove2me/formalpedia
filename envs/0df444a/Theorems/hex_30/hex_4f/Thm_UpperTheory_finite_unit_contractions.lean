-- Prove2me | Theorems.hex_30.hex_4f.Thm_UpperTheory_finite_unit_contractions
-- name    : UpperTheory.finite_unit_contractions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:08:52.151889+00:00
-- url     : https://prove2.me/theorems/304f35eb-2dd4-518a-9368-b9c3e2b9a2dc
-- title:
--   Upper Theory: finite unit contractions
-- statement:
--   The Upper Theory construction uses the finite unit contractions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteUnitContractions.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteUnitContractions.lean#L75-L95

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_f1.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteUnitContractions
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

theorem UpperTheory.finite_unit_contractions :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F), ∃ S : Finset (Fv F v ⊗[F] E)ˣ, (∀ u ∈ S, GlobalTheory.Doubling.absEv F E v u ≠ 1) ∧
          ∀ t : Fv F v ⊗[F] E, ¬ IsUnit t → ∃ u ∈ S, (u : Fv F v ⊗[F] E) * t = t := by sorry
