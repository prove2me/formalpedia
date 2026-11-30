-- Prove2me | Theorems.hex_3f.hex_bb.Thm_Formalism_MainNotions_LeviCoordinates_CSize_compl_Mod_subset
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.compl_Mod_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:14.227045+00:00
-- url     : https://prove2.me/theorems/3fbb6e58-e74e-5834-b8ac-7f77e840e888
-- title:
--   CSize: compl Mod subset
-- statement:
--   The CSize construction uses the compl Mod subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L147-L155

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LeviCoordinates.CSize
variable {X : CData} (S : CSize X)

theorem Formalism.MainNotions.LeviCoordinates.CSize.compl_Mod_subset (hS : S.Strata) {C₁ : ℝ} (hts : cn_tauS X C₁ ≤ 1 / 2) :
    (S.Mod C₁)ᶜ ⊆ ⋃ J ∈ Finset.Icc 1 X.qq, ⋃ c ∈ (Finset.univ : Finset (Composition J)), S.str J c := by sorry
