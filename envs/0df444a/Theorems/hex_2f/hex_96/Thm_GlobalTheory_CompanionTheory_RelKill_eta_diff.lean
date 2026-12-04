-- Prove2me | Theorems.hex_2f.hex_96.Thm_GlobalTheory_CompanionTheory_RelKill_eta_diff
-- name    : GlobalTheory.CompanionTheory.RelKill.eta_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:22.709156+00:00
-- url     : https://prove2.me/theorems/2f968c16-1b4f-589b-9569-8fa448126d4c
-- title:
--   Rel Kill: eta diff
-- statement:
--   The Rel Kill construction uses the eta diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L219-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L219-L233

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem GlobalTheory.CompanionTheory.RelKill.eta_diff (hFL : FormLaws) {a : ℕ} (u : Aˣ) (f f' : A) (huf : f = u * f')
    (hnz : ∀ ω : Om K A (a + 1), f • ω = 0 → ω = 0) (w w' wu : Om K A a →ₗ[A] Om K A (a + 1))
    (hw : ∀ g₀ (g : Fin a → A), w (form K g₀ g) = form K g₀ (Fin.cons f g))
    (hw' : ∀ g₀ (g : Fin a → A), w' (form K g₀ g) = form K g₀ (Fin.cons f' g))
    (hwu : ∀ g₀ (g : Fin a → A), wu (form K g₀ g) = form K g₀ (Fin.cons (u : A) g)) (ω : Om K A a)
    (η η' : Om K A (a + 1)) (hη : f • η = w ω) (hη' : f' • η' = w' ω) :
    η - η' = (↑u⁻¹ : A) • wu ω := by sorry
