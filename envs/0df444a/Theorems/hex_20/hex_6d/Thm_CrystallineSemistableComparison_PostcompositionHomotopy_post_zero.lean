-- Prove2me | Theorems.hex_20.hex_6d.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_zero
-- name    : CrystallineSemistableComparison.PostcompositionHomotopy.post_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:26.627644+00:00
-- url     : https://prove2.me/theorems/206ddd33-2b28-521a-928b-f5ea48068ae2
-- title:
--   Postcomposition Homotopy: post zero
-- statement:
--   The Postcomposition Homotopy construction uses the post zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BocksteinLemmas.lean#L78-L81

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

theorem CrystallineSemistableComparison.PostcompositionHomotopy.post_zero (K : Cx R) {F G : Shv R} (n : ℤ) (x : HK R K F n) : HK.post R K (0 : F ⟶ G) n x = 0 := by sorry
