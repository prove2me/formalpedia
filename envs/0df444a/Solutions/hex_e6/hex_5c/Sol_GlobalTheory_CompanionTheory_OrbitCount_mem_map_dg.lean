-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.mem_map_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:45:21.235522+00:00
-- url     : https://prove2.me/submissions/8f364497-2bad-47cb-af18-ad72b4d01101

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {Z : Subgroup H} {g : H × H} : g ∈ Z.map dg ↔ g.1 = g.2 ∧ g.1 ∈ Z := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨e, h⟩
    exact ⟨g.1, h, Prod.ext rfl e⟩
end GlobalTheory.CompanionTheory.OrbitCount
