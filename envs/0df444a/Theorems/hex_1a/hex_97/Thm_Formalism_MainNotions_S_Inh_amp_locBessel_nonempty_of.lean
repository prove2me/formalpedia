-- Prove2me | Theorems.hex_1a.hex_97.Thm_Formalism_MainNotions_S_Inh_amp_locBessel_nonempty_of
-- name    : Formalism.MainNotions.S.Inh.amp_locBessel_nonempty_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:15.502167+00:00
-- url     : https://prove2.me/theorems/1a971b8e-a4f2-5618-b6d8-44d6eb12ef86
-- title:
--   Inh: amp loc Bessel nonempty of
-- statement:
--   The Inh construction uses the amp loc Bessel nonempty of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L496-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L496-L500

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.amp_locBessel_nonempty_of {k r : ℕ} (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) (hlam : IsHCParam lam) (hz : inWb k r z ∧ 0 < Tz k r z)
    (hσ : amp_HDS k r ε lam) (hπ : amp_HType k r z u) (hW : amp_HHaarW k r z) : Nonempty (LocBessel k r) := by sorry
