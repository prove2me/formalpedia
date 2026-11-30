-- Prove2me | Theorems.hex_03.hex_1b.Thm_Formalism_MainNotions_LeviCoordinates_schur_relation_add_first
-- name    : Formalism.MainNotions.LeviCoordinates.schur_relation_add_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:41.345451+00:00
-- url     : https://prove2.me/theorems/031bc4b1-cb2c-553a-8ff7-1c3ed096f3a3
-- title:
--   Levi Coordinates: schur relation add first
-- statement:
--   The Levi Coordinates construction uses the schur relation add first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SchurRelationAddSecond.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SchurRelationAddSecond.lean#L26-L36

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}

theorem Formalism.MainNotions.LeviCoordinates.schur_relation_add_first {x1 x2 y x' y' : Hs} (h1 : pj_Q μ σ d x1 y x' y') (h2 : pj_Q μ σ d x2 y x' y') :
    pj_Q μ σ d (x1 + x2) y x' y' := by sorry
