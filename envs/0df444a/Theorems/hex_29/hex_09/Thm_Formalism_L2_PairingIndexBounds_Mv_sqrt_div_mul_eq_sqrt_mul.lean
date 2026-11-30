-- Prove2me | Theorems.hex_29.hex_09.Thm_Formalism_L2_PairingIndexBounds_Mv_sqrt_div_mul_eq_sqrt_mul
-- name    : Formalism.L2.PairingIndexBounds.Mv.sqrt_div_mul_eq_sqrt_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:59.458557+00:00
-- url     : https://prove2.me/theorems/290943d2-291f-5087-a377-ae131da9c04e
-- title:
--   Mv: sqrt div mul eq sqrt mul
-- statement:
--   The Mv construction uses the sqrt div mul eq sqrt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L91-L98

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.sqrt_div_mul_eq_sqrt_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ * b = (Real.sqrt (a / b))⁻¹ := by sorry
