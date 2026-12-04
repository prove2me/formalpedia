-- Prove2me | Theorems.hex_26.hex_a1.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_finiteVectors_zero
-- name    : GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.finiteVectors_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:16:04.836557+00:00
-- url     : https://prove2.me/theorems/26a104d8-7e5d-59a7-939f-d600230d2798
-- title:
--   Spec Model: finite Vectors zero
-- statement:
--   The Spec Model construction uses the finite Vectors zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L118-L138

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.finiteVectors_zero (μ : Measure (GA E 0)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Submodule ℂ (L2 (latticeGL E 0) μ)) (hi : IsIrredSubrep (R (latticeGL E 0) μ) H) :
    IsFinitePartOf μ (CuspSub.triv E zero_le_one) H := by sorry
