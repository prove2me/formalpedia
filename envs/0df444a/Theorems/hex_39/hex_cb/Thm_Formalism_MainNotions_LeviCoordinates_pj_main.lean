-- Prove2me | Theorems.hex_39.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_pj_main
-- name    : Formalism.MainNotions.LeviCoordinates.pj_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:34.293882+00:00
-- url     : https://prove2.me/theorems/39cb0815-0a58-5b63-9950-3716510ae099
-- title:
--   Levi Coordinates: pj main
-- statement:
--   The Levi Coordinates construction uses the pj main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjFdegAllPos.lean#L82-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjFdegAllPos.lean#L82-L132

import Definitions.hex_1f.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.pj_main (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (hph : Integrable (phOf X.I X.σ X.w) (muInf X))
    (hR : RepA X) (hUm : UnimodF X) (hSep : SepF X) (hTR : TensRep X) (hS : SchurS X) :
    X.ProjStep ∧ X.CountedStep := by sorry
