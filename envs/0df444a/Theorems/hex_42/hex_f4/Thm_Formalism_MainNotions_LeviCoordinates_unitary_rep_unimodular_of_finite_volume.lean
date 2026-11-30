-- Prove2me | Theorems.hex_42.hex_f4.Thm_Formalism_MainNotions_LeviCoordinates_unitary_rep_unimodular_of_finite_volume
-- name    : Formalism.MainNotions.LeviCoordinates.unitary_rep_unimodular_of_finite_volume
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:52.712643+00:00
-- url     : https://prove2.me/theorems/42f4cc2d-751d-5342-b857-65cd056ef8b3
-- title:
--   Levi Coordinates: unitary rep unimodular of finite volume
-- statement:
--   The Levi Coordinates construction uses the unitary rep unimodular of finite volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/UnitaryRepUnimodularOfFiniteVolume.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/UnitaryRepUnimodularOfFiniteVolume.lean#L29-L33

import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.unitary_rep_unimodular_of_finite_volume (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hV : X.FinVol) (h1 : X.e 1 ≠ 0) :
    RepA X ∧ UnimodF X := by sorry
