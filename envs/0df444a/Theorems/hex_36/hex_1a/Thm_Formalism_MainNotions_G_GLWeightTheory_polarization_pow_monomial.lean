-- Prove2me | Theorems.hex_36.hex_1a.Thm_Formalism_MainNotions_G_GLWeightTheory_polarization_pow_monomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.polarization_pow_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:11.670347+00:00
-- url     : https://prove2.me/theorems/361a3ae7-161f-5480-a18e-e3f7257c741b
-- title:
--   GLWeight Theory: polarization pow monomial
-- statement:
--   The GLWeight Theory construction uses the polarization pow monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L23-L46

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
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.polarization_pow_monomial (v w : σ) (hvw : v ≠ w) (k : ℕ) (m : σ →₀ ℕ) (c : K) :
    (polarizationOperator K v w ^ k) (monomial m c) =
      monomial (m - Finsupp.single w k + Finsupp.single v k) (c * ((m w).descFactorial k : K)) := by sorry
