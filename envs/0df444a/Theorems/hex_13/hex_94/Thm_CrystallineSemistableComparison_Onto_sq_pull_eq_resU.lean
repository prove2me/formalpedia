-- Prove2me | Theorems.hex_13.hex_94.Thm_CrystallineSemistableComparison_Onto_sq_pull_eq_resU
-- name    : CrystallineSemistableComparison.Onto.sq_pull_eq_resU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:20:32.348288+00:00
-- url     : https://prove2.me/theorems/13943f7a-e60f-5615-86ef-1bbb770f5ff4
-- title:
--   Onto: sq pull eq res U
-- statement:
--   The Onto construction uses the sq pull eq res U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L43-L52

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.sq_pull_eq_resU (q : Z ⟶ Spec (CommRingCat.of K)) {Q Q' : ObjectProperty (Thick (smFun Z q))} (h : Q' ≤ Q)
    (a n : ℕ) (x : HU (G q a) Q n) :
    ((incl h).sq (incl_fil h (a : ℤ)) (incl_fil h ((a : ℤ) + 1))).pull n x = (resU (G q a) h).pull n x := by sorry
