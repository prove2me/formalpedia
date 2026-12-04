-- Prove2me | Theorems.hex_2e.hex_fa.Thm_GlobalTheory_CompanionTheory_LatCris_factorial_mul_dpow_xi
-- name    : GlobalTheory.CompanionTheory.LatCris.factorial_mul_dpow_xi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:00.635475+00:00
-- url     : https://prove2.me/theorems/2efa4902-ebf0-55c7-8cd5-fd8fa3a2f7ce
-- title:
--   Lat Cris: factorial mul dpow xi
-- statement:
--   The Lat Cris construction uses the factorial mul dpow xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSub.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSub.lean#L68-L70

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
variable (l : ℕ) [Fact l.Prime]
local notation "𝔸" => Localization.Away (l : AInf ℂ_[l] l)

theorem GlobalTheory.CompanionTheory.LatCris.factorial_mul_dpow_xi (n : ℕ) :
    ((n.factorial : 𝔸)) * ACris.dpow n (xi0 l) = algebraMap (AInf ℂ_[l] l) 𝔸 (xi0 l) ^ n := by sorry
