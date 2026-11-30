-- Prove2me | Theorems.hex_16.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_RF_WeightHomogeneousLetters_isWH_letter_minorK
-- name    : Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters.isWH_letter_minorK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T01:51:22.640207+00:00
-- url     : https://prove2.me/theorems/16cf03b2-f593-5359-8810-7827479a8ae4
-- title:
--   Weight Homogeneous Letters: is WH letter minor K
-- statement:
--   The Weight Homogeneous Letters construction uses the is WH letter minor K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IsWHLetterMinorK.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IsWHLetterMinorK.lean#L63-L66

import Definitions.hex_f9.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCInv
import Definitions.hex_1c.hex_63.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowDegrees
import Definitions.hex_6a.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_IsWHLetterMinorK
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_d4.Thm_Formalism_L2_FormalSeriesBounds_RF_WeightHomogeneousMinors_isWH_letter_minorK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj MvPolynomial
open Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters
open WeightHomogeneousMinors
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
  (X : RowData C V d I J) (F : Flag X) (idx : ∀ g, I g → ℕ) (std : ∀ g t (c : Fin (X.rkF g t)), idx g (F.en g t c) = c.val)
include std

theorem Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters.isWH_letter_minorK {N k : ℕ} (g0 : Fin 2) (t0 : ZMod d) (c0 : ℕ) (g : Fin 2) (t : ZMod d) :
    IsWeightedHomogeneous (wRowG X idx (N := N) g0 t0 c0) (rename (F.letter g t) (minorK C N (X.rkF g t) k))
      (if k ≤ N ∧ k ≤ X.rkF g t ∧ (g = g0 ∧ t = t0) ∧ c0 < k then 1 else 0) := by sorry
