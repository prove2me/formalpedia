-- Prove2me | Theorems.hex_1c.hex_7f.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trInv_iff
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trInv_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:49:35.287125+00:00
-- url     : https://prove2.me/theorems/1c7ff7e9-eddb-5a41-9d17-5b09e826eace
-- title:
--   cocycles To Wach Vectors Exponent: tr Inv iff
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the tr Inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L193-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L193-L204

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trInv_iff {m : ℕ} (T : SB (GL (Fin m) k) →ₗ[ℂ] ℂ) :
    TrInv T ↔ ∀ φ, T (pull trHomeo φ) = T φ := by sorry
