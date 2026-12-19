-- Prove2me | solution 1 for GlobalTheory.Laid.bzfin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:27:41.67067+00:00
-- url     : https://prove2.me/submissions/be9d6a7b-961a-4bda-9917-fa37dc6ea144

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_CompanionTheory_BZInd_inductionFiniteLength
import Theorems.hex_7f.hex_33.Thm_GlobalTheory_CompanionTheory_Glob_inductionContragredient
import Theorems.hex_27.hex_f0.Thm_GlobalTheory_CompanionTheory_JacquetBridge_jacquetFiniteLength
import Theorems.hex_3e.hex_ea.Thm_GlobalTheory_CompanionTheory_SmGLBridge_irreducibleAdmissible
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_SmGL_IndDual_inductionContragredient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Laid
namespace GlobalTheory.Laid
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness := by
  intro k _ _ _ _

  exact ⟨CompanionTheory.SmGLBridge.irreducibleAdmissible k, CompanionTheory.JacquetBridge.jacquetFiniteLength k,
    CompanionTheory.BZInd.inductionFiniteLength k, SmGL.IndDual.inductionContragredient k⟩
end GlobalTheory.Laid
