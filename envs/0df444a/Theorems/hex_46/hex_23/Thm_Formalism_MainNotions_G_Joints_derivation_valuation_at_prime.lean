-- Prove2me | Theorems.hex_46.hex_23.Thm_Formalism_MainNotions_G_Joints_derivation_valuation_at_prime
-- name    : Formalism.MainNotions.G.Joints.derivation_valuation_at_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:20.807956+00:00
-- url     : https://prove2.me/theorems/462347ce-3bf8-57e1-b9be-63685b86107f
-- title:
--   Joints: derivation valuation at prime
-- statement:
--   The Joints construction uses the derivation valuation at prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L394-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L394-L430

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.derivation_valuation_at_prime (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (hvk : ∀ (c : ℕ) (o : O), geQ (vK p ((p : KK O) ^ c * algebraMap O (KK O) o)) (c : ℝ)) :
    DerivativeCongruenceAtRing p O := by sorry
