-- Prove2me | Theorems.hex_2d.hex_c1.Thm_GlobalTheory_St_G_SecondFactor_sum_super_eq
-- name    : GlobalTheory.St.G.SecondFactor.sum_super_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:16:54.643025+00:00
-- url     : https://prove2.me/theorems/2dc1ee5e-4b0f-541e-b567-7e1e449438a0
-- title:
--   Second Factor: sum super eq
-- statement:
--   The Second Factor construction uses the sum super eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFrameSecondFactorReversedDualBasis.lean#L235-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFrameSecondFactorReversedDualBasis.lean#L235-L252

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUpperUnitriangularSuperdiagNegStatement
import Definitions.hex_68.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameSecondFactorReversedDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
open GlobalTheory.St.G.SecondFactor

theorem GlobalTheory.St.G.SecondFactor.sum_super_eq {A : Type} [AddCommMonoid A] {n : ℕ} (f : Fin n → Fin n → A) :
    (∑ i : Fin n, if hi : i.1 + 1 < n then f i ⟨i.1 + 1, hi⟩ else 0) =
      ∑ x : Fin n, ∑ y : Fin n, (if (x : ℕ) + 1 = y then f x y else 0) := by sorry
