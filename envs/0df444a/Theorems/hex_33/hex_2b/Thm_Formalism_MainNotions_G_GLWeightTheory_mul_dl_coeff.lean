-- Prove2me | Theorems.hex_33.hex_2b.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_dl_coeff
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_dl_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:46:15.588134+00:00
-- url     : https://prove2.me/theorems/332b1f25-d51d-40df-80ea-ecba9dc6ede4
-- title:
--   GLWeight Theory: mul dl coeff
-- statement:
--   The GLWeight Theory construction uses the mul dl coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L129-L142

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet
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
variable {R : Type} [CommRing R] {ι : Type} {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
  {k1 : Type} [CommRing k1]

theorem Formalism.MainNotions.G.GLWeightTheory.mul_dl_coeff (H : MvPolynomial (ι × Fin r) k1) (m : ι × Fin r →₀ ℕ) (k : ℤ) :
    coeff m ((mul_dl LL S H).coeff k) = if eWt LL S m = k then coeff m H else 0 := by sorry
