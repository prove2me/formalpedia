-- Prove2me | Theorems.hex_19.hex_95.Thm_GlobalTheory_BCWords_isDiscreteU_of_isDiscrete
-- name    : GlobalTheory.BCWords.isDiscreteU_of_isDiscrete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:38:19.133602+00:00
-- url     : https://prove2.me/theorems/19951cc9-5159-5aae-95df-1522b18d4e80
-- title:
--   BCWords: is Discrete U of is Discrete
-- statement:
--   The BCWords construction uses the is Discrete U of is Discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsDiscreteUOfIsDiscrete.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsDiscreteUOfIsDiscrete.lean#L27-L29

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Formalism.L2.Host Formalism.UG
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.BCWords
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a N c : ℕ} {n : Fin c → ℕ}

theorem GlobalTheory.BCWords.isDiscreteU_of_isDiscrete {V : Submodule ℂ (Sm E a)} (h : IsDiscrete V) : IsDiscreteU V := by sorry
