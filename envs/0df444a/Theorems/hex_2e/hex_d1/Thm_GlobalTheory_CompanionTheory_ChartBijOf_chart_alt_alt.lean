-- Prove2me | Theorems.hex_2e.hex_d1.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_alt_alt
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.chart_alt_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:18:46.610714+00:00
-- url     : https://prove2.me/theorems/2ed10274-213e-506d-8a98-485d3fb3da73
-- title:
--   Chart Bij Of: chart alt alt
-- statement:
--   The Chart Bij Of construction uses the chart alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L167-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L167-L181

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_le_C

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

theorem GlobalTheory.CompanionTheory.ChartBijOf.chart_alt_alt (c : BChart q i π d V) (S : Finset (Fin d)) (k : Fin d) (hk : k ∈ S) (j : Fin d) :
    (π.appLE V (S.inf c.C) (inf_le_pre c ⟨k, hk⟩)).hom (c.t j) =
      (π.appLE V (S.inf c.C) (inf_le_pre c ⟨k, hk⟩)).hom (c.t k) * rs (inf_le_C c hk) (c.u k j) := by sorry
