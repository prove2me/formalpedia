-- Prove2me | Theorems.hex_45.hex_bd.Thm_Formalism_MainNotions_S_Inh_amp_cloud_iff
-- name    : Formalism.MainNotions.S.Inh.amp_cloud_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:11.825755+00:00
-- url     : https://prove2.me/theorems/45bd268e-163a-59af-9ffd-641d38cde72e
-- title:
--   Inh: amp cloud iff
-- statement:
--   The Inh construction uses the amp cloud iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L233-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L233-L257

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

theorem Formalism.MainNotions.S.Inh.amp_cloud_iff (k r N M : ℕ) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < N) (hN : 1 ≤ N) (s : Fin (2 * r + k + 1)) :
    IsCloud (amp_u k r N δ) (amp_lam k r N M) s ↔ s.val < k - 1 := by sorry
