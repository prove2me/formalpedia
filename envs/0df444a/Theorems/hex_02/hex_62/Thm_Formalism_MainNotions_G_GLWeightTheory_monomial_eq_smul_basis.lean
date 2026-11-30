-- Prove2me | Theorems.hex_02.hex_62.Thm_Formalism_MainNotions_G_GLWeightTheory_monomial_eq_smul_basis
-- name    : Formalism.MainNotions.G.GLWeightTheory.monomial_eq_smul_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:31:14.96805+00:00
-- url     : https://prove2.me/theorems/0262efe1-43db-5b81-9fb6-9a06d36f2f5e
-- title:
--   GLWeight Theory: monomial eq smul basis
-- statement:
--   The GLWeight Theory construction uses the monomial eq smul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerMonomialExpansion.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerMonomialExpansion.lean#L13-L15

import Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
import Definitions.hex_55.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.monomial_eq_smul_basis {K σ : Type} [CommRing K] (m : σ →₀ ℕ) (c : K) :
    monomial m c = c • (basisMonomials σ K m) := by sorry
