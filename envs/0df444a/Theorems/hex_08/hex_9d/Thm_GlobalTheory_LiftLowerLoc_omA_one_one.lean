-- Prove2me | Theorems.hex_08.hex_9d.Thm_GlobalTheory_LiftLowerLoc_omA_one_one
-- name    : GlobalTheory.LiftLowerLoc.omA_one_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:02.702533+00:00
-- url     : https://prove2.me/theorems/089d9fe3-3e39-5d11-936e-8e5104bc0b93
-- title:
--   Lift Lower Loc: om A one one
-- statement:
--   The Lift Lower Loc construction uses the om A one one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemSpan.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemSpan.lean#L24-L27

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_87.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReduction
import Definitions.hex_08.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LiftLowerLoc

theorem GlobalTheory.LiftLowerLoc.omA_one_one {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ν β : kˣ →* ℂˣ) (Φ : Matrix A D k → ℂ) : omA ν β (1 : GL A k) (1 : GL D k) Φ = Φ := by sorry
