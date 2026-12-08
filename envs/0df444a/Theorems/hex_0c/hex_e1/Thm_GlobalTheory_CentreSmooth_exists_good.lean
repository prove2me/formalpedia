-- Prove2me | Theorems.hex_0c.hex_e1.Thm_GlobalTheory_CentreSmooth_exists_good
-- name    : GlobalTheory.CentreSmooth.exists_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:36.020603+00:00
-- url     : https://prove2.me/theorems/0ce183fe-14be-5af3-8ec1-0e4ec4c3dca6
-- title:
--   Centre Smooth: exists good
-- statement:
--   The Centre Smooth construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L158-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L158-L173

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CentreSmooth.exists_good {D : Module.End ℂ (Sm E a)} (hD : D ∈ Algebra.adjoin ℂ (Set.range (lie E a))) :
    ∃ D', Good ν D' ∧ ∀ g φ, chartL g (D φ) = D' (chartL g φ) := by sorry
