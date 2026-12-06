-- Prove2me | Theorems.hex_12.hex_49.Thm_CrystallineSemistableComparison_Pb_nu_red
-- name    : CrystallineSemistableComparison.Pb.nu_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:13:41.890933+00:00
-- url     : https://prove2.me/theorems/1249d9a6-ca67-55b1-b5b3-64de178c652f
-- title:
--   Pb: nu red
-- statement:
--   The Pb construction uses the nu red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/NuPull.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/NuPull.lean#L40-L43

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_81.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonReductionCompatStatement
import Definitions.hex_6d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonFrobeniusCompatStatement
import Definitions.hex_8f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonGaloisFixedStatement
import Definitions.hex_e3.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonPullbackCompatStatement
import Definitions.hex_30.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuReductionCompatStatement
import Definitions.hex_4c.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompatStatement
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuGaloisCompatStatement
import Definitions.hex_3f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuPullbackCompatStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuReductionCompatStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuGaloisCompatStatement
import Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
import Definitions.hex_a5.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicCompleteStatement
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Theorems.hex_8c.hex_9b.Thm_GlobalTheory_CompanionTheory_NuRed_nu_red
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
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Pb.nu_red (r : Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (n j : ℕ)
    (x : B.Hc (B.schFn M.p) (okToOC l K) true (n + 1) j) :
    (redT r M (Nat.le_succ n)).pull j (Mid.nu r M (n + 1) j hT x) =
      Mid.nu r M n j hT (B.redHc (B.schFn M.p) (okToOC l K) true (Nat.le_succ n) j x) := by sorry
