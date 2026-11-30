-- Prove2me | Theorems.hex_3b.hex_b9.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_nsmul
-- name    : CrystallineSemistableComparison.PostcompositionHomotopy.post_nsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:08:24.98232+00:00
-- url     : https://prove2.me/theorems/3bb978df-0aa6-50aa-8a9f-91935ae18e45
-- title:
--   Postcomposition Homotopy: post nsmul
-- statement:
--   The Postcomposition Homotopy construction uses the post nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L83-L87

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.PostcompositionHomotopy.post_nsmul (K : Cx R) {F G : Shv R} (f : F ⟶ G) (n : ℤ) (k : ℕ) (x : HK R K F n) :
    HK.post R K (k • f) n x = k • HK.post R K f n x := by sorry
