-- Prove2me | Theorems.hex_1e.hex_00.Thm_Formalism_MainNotions_S_Inh_amp_hDS_of_locBessel
-- name    : Formalism.MainNotions.S.Inh.amp_hDS_of_locBessel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:19.064536+00:00
-- url     : https://prove2.me/theorems/1e0003d7-5224-5cd8-937f-4c10e1d42c70
-- title:
--   Inh: amp h DS of loc Bessel
-- statement:
--   The Inh construction uses the amp h DS of loc Bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L502-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L502-L505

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

theorem Formalism.MainNotions.S.Inh.amp_hDS_of_locBessel {k r : ℕ} (L : LocBessel k r) :
    amp_HDS k r L.ε L.lam ∧ amp_HType k r L.z L.u ∧ amp_HType k r L.z' L.u' ∧ amp_HHaarW k r L.z ∧ amp_HHaarW k r L.z' := by sorry
