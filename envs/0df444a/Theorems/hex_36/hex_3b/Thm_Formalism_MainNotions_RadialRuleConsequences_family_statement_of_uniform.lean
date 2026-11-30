-- Prove2me | Theorems.hex_36.hex_3b.Thm_Formalism_MainNotions_RadialRuleConsequences_family_statement_of_uniform
-- name    : Formalism.MainNotions.RadialRuleConsequences.family_statement_of_uniform
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:06:50.813949+00:00
-- url     : https://prove2.me/theorems/363b2ca9-29bd-56c6-9fb9-a5b6e013ec43
-- title:
--   Radial Rule Consequences: family statement of uniform
-- statement:
--   The Radial Rule Consequences construction uses the family statement of uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L307-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L307-L311

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.RadialRuleConsequences.family_statement_of_uniform (H : UniformExportStatement) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) :
    ∃ Cg₀ CI₀ C0₀ CA₀ : ℝ, ∀ Cg ≥ Cg₀, ∀ CI ≥ CI₀, ∀ C0 ≥ C0₀, ∀ CA ≥ CA₀, ∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps),
      KudlaFamilyStatement Fm CB Co Cd Cv C1 C2 Cs c C₁ Cg CI C0 CA := by sorry
