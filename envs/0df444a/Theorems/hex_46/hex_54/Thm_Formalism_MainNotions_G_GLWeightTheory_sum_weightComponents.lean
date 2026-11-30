-- Prove2me | Theorems.hex_46.hex_54.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_weightComponents
-- name    : Formalism.MainNotions.G.GLWeightTheory.sum_weightComponents
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:49:07.637133+00:00
-- url     : https://prove2.me/theorems/4654426b-f3d2-4404-b905-7ca1ca36db32
-- title:
--   GLWeight Theory: sum weight Components
-- statement:
--   The GLWeight Theory construction uses the sum weight Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L22-L33

import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.sum_weightComponents {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
    (F : MvPolynomial (ι × Fin n) R) :
    F = ∑ nu ∈ F.support.image (fun m => wtS LL S m), weightComponent LL S nu F := by sorry
