-- Prove2me | Theorems.hex_04.hex_92.Thm_GlobalTheory_MomOne_ThetaQuot_inOK_mul
-- name    : GlobalTheory.MomOne.ThetaQuot.inOK_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:54:06.83177+00:00
-- url     : https://prove2.me/theorems/04925426-3c40-5660-aa8c-ae94ba1c60ea
-- title:
--   Theta Quot: in OK mul
-- statement:
--   The Theta Quot construction uses the in OK mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaNormQuotientEllipticUnitSeries.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaNormQuotientEllipticUnitSeries.lean#L51-L63

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_6b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPolesStatement
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLawsStatement
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_94.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaNormQuotientEllipticUnitSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaQuot

theorem GlobalTheory.MomOne.ThetaQuot.inOK_mul (d : ℕ) (hd : d % 4 = 3) {α β : ℂ} (ha : InOK d α) (hb : InOK d β) : InOK d (α * β) := by sorry
