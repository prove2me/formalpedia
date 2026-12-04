-- Prove2me | Theorems.hex_00.hex_01.Thm_GlobalTheory_CompanionTheory_PDTrunc_q_tf
-- name    : GlobalTheory.CompanionTheory.PDTrunc.q_tf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:59:42.662157+00:00
-- url     : https://prove2.me/theorems/0001f8b5-b49f-57db-89ca-e73c00bb4044
-- title:
--   PDTrunc: q tf
-- statement:
--   The PDTrunc construction uses the q tf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L211-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L211-L228

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}

theorem GlobalTheory.CompanionTheory.PDTrunc.q_tf (T : Thick (nlFun γ 0 X q κ)) {l s : ℕ} (hs : 1 ≤ s)
    (h : l = 1 ∨ ∀ (r : ℕ) (x : T.B), (l : T.B) * x ∈ T.pdPow r → x ∈ T.pdPow r) (r : ℕ) (x : (qT T hs).B)
    (hx : (l : (qT T hs).B) * x ∈ (qT T hs).pdPow r) : x ∈ (qT T hs).pdPow r := by sorry
