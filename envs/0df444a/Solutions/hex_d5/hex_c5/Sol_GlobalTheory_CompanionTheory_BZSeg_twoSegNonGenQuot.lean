-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSeg.twoSegNonGenQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:05.491485+00:00
-- url     : https://prove2.me/submissions/52d6a5a8-8a43-4a29-af6e-c57be2a07ca8

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Definitions.hex_34.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoSegmentNongenericQuotient
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_CompanionTheory_BZSeg_twoSegNonGenQuot_of_char
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg
open GlobalTheory.CompanionTheory.BZSeg.TwoSeg
namespace GlobalTheory.CompanionTheory.BZSeg
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZSeg.TwoSegGenericSub k → GlobalTheory.BZSeg.WhitRankTwoSeg k → GlobalTheory.BZSeg.TwoSegNonGenQuot k := by
  intro k _ _ _ _ hsub hrank
  obtain ⟨ψ, hψ, h1⟩ := exists_continuous_addChar_ne_one k
  exact twoSegNonGenQuot_of_char hψ h1 hsub hrank
end GlobalTheory.CompanionTheory.BZSeg
