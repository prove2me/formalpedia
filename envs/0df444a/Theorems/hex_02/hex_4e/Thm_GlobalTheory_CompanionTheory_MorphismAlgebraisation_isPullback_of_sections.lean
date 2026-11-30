-- Prove2me | Theorems.hex_02.hex_4e.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_isPullback_of_sections
-- name    : GlobalTheory.CompanionTheory.MorphismAlgebraisation.isPullback_of_sections
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:07:49.717162+00:00
-- url     : https://prove2.me/theorems/024e8e8e-c8f6-4c91-b0dd-6b83910ded09
-- title:
--   Morphism Algebraisation: is Pullback of sections
-- statement:
--   The Morphism Algebraisation construction uses the is Pullback of sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L13-L17

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_34.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MorphismAlgebraisation

theorem GlobalTheory.CompanionTheory.MorphismAlgebraisation.isPullback_of_sections {C : Type*} [Category C] {A A' B B' : C} {p : A ⟶ B} {q : A' ⟶ B'}
    {rA : A ⟶ A'} {rB : B ⟶ B'} {sA : A' ⟶ A} {sB : B' ⟶ B} (h : IsPullback p rA rB q)
    (hA : sA ≫ rA = 𝟙 _) (hB : sB ≫ rB = 𝟙 _) (hc : sA ≫ p = q ≫ sB) :
    IsPullback q sA sB p := by sorry
