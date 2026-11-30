-- Prove2me | Theorems.hex_34.hex_fe.Thm_GlobalTheory_MomOne_SmallTranslate_flow
-- name    : GlobalTheory.MomOne.SmallTranslate.flow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:59.048835+00:00
-- url     : https://prove2.me/theorems/34feed7b-0faf-4c66-9942-e44ef74fd62c
-- title:
--   Small Translate: flow
-- statement:
--   The Small Translate construction uses the flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MultiplicativeShiftEqTranslateBySmallPoint.lean#L121-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MultiplicativeShiftEqTranslateBySmallPoint.lean#L121-L162

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.SmallTranslate.flow (M : Mdl q) (ω : ℂ_[q]) (p : ℂ) (hM : M.Ok) (hp : M.Small p) :
    hat M.ι (C ω * logS) (fun z => M.w (z + p)) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (Peq M.W) ∧
    DT (hat M.ι (C ω * logS) (fun z => M.u (z + p))) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (MvPolynomial.C ω * Pu M.W (M.ι M.c)) ∧
    DT (hat M.ι (C ω * logS) (fun z => M.w (z + p))) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (MvPolynomial.C ω * Pw M.W (M.ι M.c)) := by sorry
