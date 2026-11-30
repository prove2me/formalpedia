-- Prove2me | Theorems.hex_09.hex_f2.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_square
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_square
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:05.724204+00:00
-- url     : https://prove2.me/theorems/09f2ac5f-63a5-5248-9a7d-43717615e4d5
-- title:
--   GLWeight Theory: mul square
-- statement:
--   The GLWeight Theory construction uses the mul square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L155-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L155-L253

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

theorem Formalism.MainNotions.G.GLWeightTheory.mul_square (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) (h : g0 * g0inv = 1)
    (hK : (C : k1 →+* MvPolynomial (ι × Fin r) k1).mapMatrix g0 *
      (C : k1 →+* MvPolynomial (ι × Fin r) k1).mapMatrix g0inv = 1) :
    (eval₂Hom (AddMonoidAlgebra.mapRingHom ℤ (mul_sp ((C : k1 →+* MvPolynomial (ι × Fin r) k1).comp j) _ _ hK))
      (fun v => LaurentPolynomial.C (mul_xx LL S g0 g0inv v))).comp (twistSub LL S (lastIdx r)) =
      (mul_dl LL S).comp (eBeta LL S j g0 g0inv) := by sorry
