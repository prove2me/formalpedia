-- Prove2me | Theorems.hex_29.hex_3b.Thm_GlobalTheory_nval_algebraMap_eq
-- name    : GlobalTheory.nval_algebraMap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:05:34.648859+00:00
-- url     : https://prove2.me/theorems/293b96ae-a479-5469-8d7d-031680bb057c
-- title:
--   Global Theory: nval algebra Map eq
-- statement:
--   The Global Theory construction uses the nval algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationAlgebraMapEq.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationAlgebraMapEq.lean#L41-L48

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationAlgebraMapEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsDiscreteValuationRing

theorem GlobalTheory.nval_algebraMap_eq : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')], Function.Injective (algebraMap O O') → ∀ (l : ℕ) (x : O), Formalism.MainNotions.BlochKatoReduction.Gen.nval O' l (algebraMap O O' x) = Formalism.MainNotions.BlochKatoReduction.Gen.nval O l x := by sorry
