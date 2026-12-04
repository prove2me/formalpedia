-- Prove2me | Theorems.hex_42.hex_53.Thm_GlobalTheory_CompanionTheory_PolySes_dX_surj
-- name    : GlobalTheory.CompanionTheory.PolySes.dX_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:07.331039+00:00
-- url     : https://prove2.me/theorems/425325ca-6543-5f9c-8505-b04d83ee4297
-- title:
--   Poly Ses: d X surj
-- statement:
--   The Poly Ses construction uses the d X surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L180-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L180-L202

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}

theorem GlobalTheory.CompanionTheory.PolySes.dX_surj (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) (T : C) :
    Function.Surjective (dX Q h₁ h₂ h₃ h₄ T) := by sorry
