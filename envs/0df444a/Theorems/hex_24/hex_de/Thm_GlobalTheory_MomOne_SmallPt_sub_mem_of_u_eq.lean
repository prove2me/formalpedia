-- Prove2me | Theorems.hex_24.hex_de.Thm_GlobalTheory_MomOne_SmallPt_sub_mem_of_u_eq
-- name    : GlobalTheory.MomOne.SmallPt.sub_mem_of_u_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:26.47342+00:00
-- url     : https://prove2.me/theorems/24ded9bc-514f-480a-b5d3-9fa526d2a68e
-- title:
--   Small Pt: sub mem of u eq
-- statement:
--   The Small Pt construction uses the sub mem of u eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L243-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L243-L280

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}

theorem GlobalTheory.MomOne.SmallPt.sub_mem_of_u_eq (h : M.Ok) {p p' : ℂ} (hp : M.Small p) (hp' : M.Small p')
    (e : M.u p = M.u p') : p - p' ∈ M.L.lattice := by sorry
