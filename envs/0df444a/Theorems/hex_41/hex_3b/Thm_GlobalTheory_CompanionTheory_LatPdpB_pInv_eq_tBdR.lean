-- Prove2me | Theorems.hex_41.hex_3b.Thm_GlobalTheory_CompanionTheory_LatPdpB_pInv_eq_tBdR
-- name    : GlobalTheory.CompanionTheory.LatPdpB.pInv_eq_tBdR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:20.442499+00:00
-- url     : https://prove2.me/theorems/413bb94d-ce5f-504c-8e9c-6e31553337ad
-- title:
--   Lat Pdp B: p Inv eq t Bd R
-- statement:
--   The Lat Pdp B construction uses the p Inv eq t Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFiltrationSpanTPow.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFiltrationSpanTPow.lean#L91-L105

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPow
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPow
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
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPdpB
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatPdpB.pInv_eq_tBdR {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (t : (per l K).P)
    (ht : (t : (per l K).B) = (per l K).tB) : pInv l t = tBdR l := by sorry
