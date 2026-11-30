-- Prove2me | Theorems.hex_00.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_lagrange_projector_mem_weightSpace
-- name    : Formalism.MainNotions.G.GLWeightTheory.lagrange_projector_mem_weightSpace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:38.605921+00:00
-- url     : https://prove2.me/theorems/00dead3b-d93b-54ad-9335-9189177faf80
-- title:
--   GLWeight Theory: lagrange projector mem weight Space
-- statement:
--   The GLWeight Theory construction uses the lagrange projector mem weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L150-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L150-L167

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.lagrange_projector_mem_weightSpace (E : GLOps n K V) (t : Finset (Fin n → ℤ))
    (ht : (⊤ : Submodule K V) ≤ ⨆ mu ∈ t, weightSp E mu) (mu : Fin n → ℤ) (x : V) :
    lagrangeProjector E mu t.toList x ∈ weightSp E mu := by sorry
