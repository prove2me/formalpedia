-- Prove2me | Theorems.hex_36.hex_0b.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_form_key
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.form_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:43.960406+00:00
-- url     : https://prove2.me/theorems/360b206c-1d81-5410-9bb7-4eb19594cfb9
-- title:
--   Onto First Chern Cocycle: form key
-- statement:
--   The Onto First Chern Cocycle construction uses the form key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PderivComp1PtZeroEqZero.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PderivComp1PtZeroEqZero.lean#L40-L60

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {B : Type} [CommRing B] (a b : Ideal B)

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.form_key (hab : ∀ x y, x ∈ a → y ∈ a → x * y ∈ b) {W W' Wi t ti c m u e g : B}
    (hW : W = W' * (t * m)) (hWi : W' * Wi = 1) (hti : t * ti = 1) (hcm : c * m = 1)
    (h1 : W - 1 ∈ a) (h2 : W' - 1 ∈ a) (h3 : t * u - 1 ∈ a) (h4 : c * e - 1 ∈ a) (h5 : g + t ∈ a) :
    u - e ∈ a ∧ (W - 1) - (W' - 1) - ((t * u - 1) - (c * e - 1)) - g * (u - e) ∈ b := by sorry
