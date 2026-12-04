-- Prove2me | Theorems.hex_2f.hex_7a.Thm_PositivityTheory_jumpWindows_CharacterNondegenerate_chi_apply
-- name    : PositivityTheory.jumpWindows.CharacterNondegenerate.chi_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:43.833014+00:00
-- url     : https://prove2.me/theorems/2f7a8771-41a0-52a5-9cef-4428510cd091
-- title:
--   Character Nondegenerate: chi apply
-- statement:
--   The Character Nondegenerate construction uses the chi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CharacterNondegenerate.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CharacterNondegenerate.lean#L16-L16

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_59.hex_0d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CharacterNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CharacterNondegenerate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.jumpWindows.CharacterNondegenerate.chi_apply (ψ : AddChar (Ad E) ℂ) (z : Cinf E) : chi ψ z = ψ (sInf E z) := by sorry
