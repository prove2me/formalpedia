-- Prove2me | Theorems.hex_3b.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_of_generators
-- name    : Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_of_generators
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:08:59.282296+00:00
-- url     : https://prove2.me/theorems/3be05b0f-8cee-4bc5-9c42-9882d69ae92e
-- title:
--   GLWeight Theory: substitution preserves of generators
-- statement:
--   The GLWeight Theory construction uses the substitution preserves of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L46-L64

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
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  {L : Type} [Field L] (φ : R →+* L) (W : Submodule R (MvPolynomial (ι × Fin n) R))

theorem Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_of_generators (h h' : Matrix (Fin n) (Fin n) L)
    (hw : ∀ w ∈ W, matrixSubst LL S φ h h' w ∈ scalarExtension φ W) : SubstitutionPreservesExtension LL S φ W h h' := by sorry
