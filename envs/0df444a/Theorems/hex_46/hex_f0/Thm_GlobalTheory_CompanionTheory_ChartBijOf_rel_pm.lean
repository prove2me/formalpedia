-- Prove2me | Theorems.hex_46.hex_f0.Thm_GlobalTheory_CompanionTheory_ChartBijOf_rel_pm
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.rel_pm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:45:55.262196+00:00
-- url     : https://prove2.me/theorems/46f04a3e-f5a7-58a4-abab-136a3e6411a3
-- title:
--   Chart Bij Of: rel pm
-- statement:
--   The Chart Bij Of construction uses the rel pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L81-L104

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT

theorem GlobalTheory.CompanionTheory.ChartBijOf.rel_pm (hH : ChartFormsCechExact) (K : Type) [Field K] [CharZero K] (A : Type) [CommRing A] [Algebra K A] (n d : ℕ)
    (hd : 0 < d) (C : ChartRings K A n d) (a : ℕ) :
    ∃ (P : PM.{0} K (Fin d)) (e : ∀ S, P.M S ≃ₗ[K] relOm K (C.I S) a),
      (∀ (S T : Finset (Fin d)) (h : S ⊆ T) (y : P.M S),
        ((e T (P.res h y) : relOm K (C.I T) a) : Om K (C.R T) a) = omMap (C.res h) a ((e S y : relOm K (C.I S) a) : Om K (C.R S) a)) ∧
      P.Ex := by sorry
