-- Prove2me | Theorems.hex_39.hex_05.Thm_GlobalTheory_CompanionTheory_BZSegQuot_stdQuotGeneric_of_irr
-- name    : GlobalTheory.CompanionTheory.BZSegQuot.stdQuotGeneric_of_irr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:29.844624+00:00
-- url     : https://prove2.me/theorems/3905b43e-58b6-5d8a-b8bd-6466d0430abe
-- title:
--   BZSeg Quot: std Quot Generic of irr
-- statement:
--   The BZSeg Quot construction uses the std Quot Generic of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardQuotientGenericOfIrreducible.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardQuotientGenericOfIrreducible.lean#L12-L24

import Mathlib
import Definitions.hex_d7.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_StdIrrQuotGeneric
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_9b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardQuotientGenericOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegQuot

theorem GlobalTheory.CompanionTheory.BZSegQuot.stdQuotGeneric_of_irr : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.StdIrrQuotGeneric k → GlobalTheory.BZSeg.ProdIrrFiniteLength k →
    GlobalTheory.BZSeg.StdQuotGeneric k := by sorry
