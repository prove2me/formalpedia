-- Prove2me | Theorems.hex_00.hex_46.Thm_GlobalTheory_TwistDet_pow_val_neg
-- name    : GlobalTheory.TwistDet.pow_val_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:10:42.362125+00:00
-- url     : https://prove2.me/theorems/0046652f-df04-598c-917a-0af136e93c7b
-- title:
--   Twist Det: pow val neg
-- statement:
--   The Twist Det construction uses the pow val neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L26-L28

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_57.hex_61.Thm_Formalism_FrobeniusOrbits_Galois_pow_val_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet

theorem GlobalTheory.TwistDet.pow_val_neg {A : Type} [CommGroup A] {n : ℕ} [NeZero n] {u : A} (hu : u ^ n = 1) (x : ZMod n) :
    u ^ (-x).val = (u ^ x.val)⁻¹ := by sorry
