-- Prove2me | Theorems.hex_0d.hex_37.Thm_GlobalTheory_CompanionTheory_BZReducible_cusp_times_nu_reducible
-- name    : GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:24.170223+00:00
-- url     : https://prove2.me/theorems/0d37796c-2d88-5995-b2c9-71a8ea3f59b3
-- title:
--   BZReducible: cusp times nu reducible
-- statement:
--   The BZReducible construction uses the cusp times nu reducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoReducible.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoReducible.lean#L8-L11

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_07.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FalseOfOpenParts
import Definitions.hex_0e.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZReducible

theorem GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
    ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ¬ (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)).IsIrreducible := by sorry
