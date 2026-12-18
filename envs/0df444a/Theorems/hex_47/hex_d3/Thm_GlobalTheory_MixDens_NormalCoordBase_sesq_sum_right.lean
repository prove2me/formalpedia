-- Prove2me | Theorems.hex_47.hex_d3.Thm_GlobalTheory_MixDens_NormalCoordBase_sesq_sum_right
-- name    : GlobalTheory.MixDens.NormalCoordBase.sesq_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:13:28.364586+00:00
-- url     : https://prove2.me/theorems/47d363c6-2798-5441-86db-e8264bf3dcfb
-- title:
--   Normal Coord Base: sesq sum right
-- statement:
--   The Normal Coord Base construction uses the sesq sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityOfTriangular.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityOfTriangular.lean#L72-L80

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_d0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangular
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.NormalCoordBase

theorem GlobalTheory.MixDens.NormalCoordBase.sesq_sum_right {W M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
    {F : W → W → M} (hF : IsSesq F) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → W) (y : W) :
    F y (∑ a ∈ s, c a • x a) = ∑ a ∈ s, starRingEnd ℂ (c a) • F y (x a) := by sorry
