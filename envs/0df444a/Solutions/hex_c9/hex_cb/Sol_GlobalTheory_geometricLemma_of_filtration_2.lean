-- Prove2me | solution 2 for GlobalTheory.geometricLemma_of_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:44:07.558574+00:00
-- url     : https://prove2.me/submissions/3a586806-15a9-4c1b-839a-0c0f854bc4d2

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_a4.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaCellSemisimplificationGLStatement
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Theorems.hex_36.hex_f1.Thm_GlobalTheory_T_geometricLemma_cell_semisimplification_GL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GeometricLemmaFiltration →
      GlobalTheory.Published.GeometricLemma := by
  intro hB hF k _ _ _ _
  exact ⟨hF k, GlobalTheory.T.geometricLemma_cell_semisimplification_GL hB k⟩
end GlobalTheory
