-- Prove2me | Theorems.hex_34.hex_2c.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trAnti_iff
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trAnti_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:49:33.906395+00:00
-- url     : https://prove2.me/theorems/342c2a50-f0b2-5d88-b99d-edcff7db9e3c
-- title:
--   cocycles To Wach Vectors Exponent: tr Anti iff
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the tr Anti iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L206-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L206-L217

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

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trAnti_iff {m : ℕ} (T : SB (GL (Fin m) k) →ₗ[ℂ] ℂ) :
    TrAnti T ↔ ∀ φ, T (pull trHomeo φ) = -T φ := by sorry
