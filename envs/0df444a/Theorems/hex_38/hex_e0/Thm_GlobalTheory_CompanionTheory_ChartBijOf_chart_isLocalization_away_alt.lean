-- Prove2me | Theorems.hex_38.hex_e0.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_isLocalization_away_alt
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.chart_isLocalization_away_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:02.527311+00:00
-- url     : https://prove2.me/theorems/38e012e0-2cb1-54d1-81f4-ead6f925b512
-- title:
--   Chart Bij Of: chart is Localization away alt
-- statement:
--   The Chart Bij Of construction uses the chart is Localization away alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L136-L142

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}

theorem GlobalTheory.CompanionTheory.ChartBijOf.chart_isLocalization_away_alt (c : BChart q i π d V) (S : Finset (Fin d)) (k : Fin d) (D₁ D₂ : Y.Opens) (e₁ : D₁ = c.C k)
    (e₂ : D₂ = Y.basicOpen (∏ j ∈ S, c.u k j)) (h : D₂ ≤ D₁) (hu : D₁ ≤ c.C k) :
    letI : Algebra (Sec (π ≫ q) D₁) (Sec (π ≫ q) D₂) := (secRes (π ≫ q) h).toRingHom.toAlgebra
    IsLocalization.Away (R := Sec (π ≫ q) D₁) (∏ j ∈ S, rs hu (c.u k j)) (Sec (π ≫ q) D₂) := by sorry
