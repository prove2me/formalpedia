-- Prove2me | Theorems.hex_2d.hex_b5.Thm_Formalism_MainNotions_S_Inh_amp_locOk_exists_of
-- name    : Formalism.MainNotions.S.Inh.amp_locOk_exists_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:16.880134+00:00
-- url     : https://prove2.me/theorems/2db5ccc3-989a-500a-8aa8-ecf3ea3a678d
-- title:
--   Inh: amp loc Ok exists of
-- statement:
--   The Inh construction uses the amp loc Ok exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L507-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L507-L524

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

theorem Formalism.MainNotions.S.Inh.amp_locOk_exists_of (D : D7) (Ch Cg : ℝ) (lam lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (u u' : Fin D.R.k → ℝ) (ka b κ : ℝ) (hlam : IsHCParam lam)
    (hz : inWb D.R.k D.R.rS z ∧ 0 < Tz D.R.k D.R.rS z) (hz' : inWb D.R.k D.R.rS z' ∧ 0 < Tz D.R.k D.R.rS z')
    (hσ : amp_HDS D.R.k D.R.rS (epsSH D.R) lam) (hπ : amp_HType D.R.k D.R.rS z u) (hπ' : amp_HType D.R.k D.R.rS z' u')
    (hW : amp_HHaarW D.R.k D.R.rS z) (hW' : amp_HHaarW D.R.k D.R.rS z')
    (hStd : StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) lam0 u u' (Tz D.R.k D.R.rS z * (κ / ka) ^ (2 * D.R.rS))
      (Tz D.R.k D.R.rS z' * (κ / ka) ^ (2 * D.R.rS)) ka b)
    (h1 : 1 ≤ Tz D.R.k D.R.rS z * κ ^ (2 * D.R.rS)) (h2 : 1 ≤ Tz D.R.k D.R.rS z' * κ ^ (2 * D.R.rS)) :
    ∃ L : LocBessel D.R.k D.R.rS, LocOk D Ch Cg L lam0 ka b κ ∧ L.lam = lam ∧ L.z = z ∧ L.z' = z' := by sorry
