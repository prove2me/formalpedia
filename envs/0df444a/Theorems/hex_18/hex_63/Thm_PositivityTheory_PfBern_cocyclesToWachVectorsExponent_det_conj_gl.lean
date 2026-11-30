-- Prove2me | Theorems.hex_18.hex_63.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_det_conj_gl
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_gl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:50:48.916923+00:00
-- url     : https://prove2.me/theorems/1863583e-7446-553d-ad63-c2b46a306f3f
-- title:
--   cocycles To Wach Vectors Exponent: det conj gl
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the det conj gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L280-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L280-L282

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

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_gl {m : ℕ} (h x : GL (Fin m) k) :
    (((h * x * h⁻¹ : GL (Fin m) k)) : Matrix (Fin m) (Fin m) k).det = (x : Matrix (Fin m) (Fin m) k).det := by sorry
