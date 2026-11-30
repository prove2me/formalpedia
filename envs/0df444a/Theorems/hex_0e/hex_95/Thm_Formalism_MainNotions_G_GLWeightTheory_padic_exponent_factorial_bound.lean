-- Prove2me | Theorems.hex_0e.hex_95.Thm_Formalism_MainNotions_G_GLWeightTheory_padic_exponent_factorial_bound
-- name    : Formalism.MainNotions.G.GLWeightTheory.padic_exponent_factorial_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:56:29.241583+00:00
-- url     : https://prove2.me/theorems/0e95e7cd-d47c-5906-947d-ca24d6030db4
-- title:
--   GLWeight Theory: padic exponent factorial bound
-- statement:
--   The GLWeight Theory construction uses the padic exponent factorial bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L115-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L115-L151

import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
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
variable {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.padic_exponent_factorial_bound (p : ℕ) [Fact p.Prime] (m : σ →₀ ℕ) (v w : σ) (hvw : v ≠ w) (k : ℕ) (hk : k ≤ m w) :
    padicValNat p (expFact m) ≤ 2 * padicValNat p ((m w).choose k) +
      padicValNat p (expFact (m - Finsupp.single w k + Finsupp.single v k)) := by sorry
