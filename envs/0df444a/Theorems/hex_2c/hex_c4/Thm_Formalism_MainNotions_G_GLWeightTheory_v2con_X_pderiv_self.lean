-- Prove2me | Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_X_pderiv_self
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2con_X_pderiv_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:50.174343+00:00
-- url     : https://prove2.me/theorems/2cc46524-f402-50ee-a20a-9d11027a776f
-- title:
--   GLWeight Theory: v2con X pderiv self
-- statement:
--   The GLWeight Theory construction uses the v2con X pderiv self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L17-L24

import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
import Definitions.hex_d2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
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

theorem Formalism.MainNotions.G.GLWeightTheory.v2con_X_pderiv_self {R : Type*} [CommRing R] {σ : Type*} (v : σ) (m : σ →₀ ℕ) (c : R) :
    (X v : MvPolynomial σ R) * pderiv v (monomial m c) = monomial m (c * (m v : R)) := by sorry
