-- Prove2me | Theorems.hex_3e.hex_f9.Thm_GlobalTheory_DualPairCheck_sum_small
-- name    : GlobalTheory.DualPairCheck.sum_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:26:12.962411+00:00
-- url     : https://prove2.me/theorems/3ef9cc44-67e2-56bf-b77a-c5028e62b1e8
-- title:
--   Dual Pair Check: sum small
-- statement:
--   The Dual Pair Check construction uses the sum small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L35-L44

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A : Type} [CommRing A] {m n : ℕ}

theorem GlobalTheory.DualPairCheck.sum_small (σ : A →+* A) (P : Matrix (Fin m) (Fin m) A) (Q : Matrix (Fin n) (Fin n) A)
    (x y : Matrix (Fin m) (Fin n) A) :
    ∑ i, ∑ j, ∑ k, ∑ l, σ (x i j) * P k i * Q j l * y k l = (x.map σ * Q * yᵀ * P).trace := by sorry
