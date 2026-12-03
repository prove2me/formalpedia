-- Prove2me | Theorems.hex_0f.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_crystalline_filtration_l_saturated
-- name    : GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_l_saturated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:03:52.981252+00:00
-- url     : https://prove2.me/theorems/0f2ff064-574f-53c4-81e6-3311638a465f
-- title:
--   Perf Fil: crystalline filtration l saturated
-- statement:
--   The Perf Fil construction uses the crystalline filtration l saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationSaturated.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationSaturated.lean#L17-L44

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_3a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineGradedPiecesDescriptionStatement
import Definitions.hex_d1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisorStatement
import Definitions.hex_d0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil

theorem GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_l_saturated : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (r : ℕ) (z : A.Acr0),
    (l : A.Acr0) * z ∈ A.Fil0 r → z ∈ A.Fil0 r := by sorry
