-- Prove2me | Theorems.hex_2d.hex_9f.Thm_GlobalTheory_WDivE_quotE_mem_A
-- name    : GlobalTheory.WDivE.quotE_mem_A
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:02.149731+00:00
-- url     : https://prove2.me/theorems/2d9f6801-3d21-4610-9881-e9bfec9ebc96
-- title:
--   WDiv E: quot E mem A
-- statement:
--   The WDiv E construction uses the quot E mem A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionEisensteinPowIntegral.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionEisensteinPowIntegral.lean#L35-L39

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_90.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionEisensteinPowIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.WDivE
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] (e : ℕ) [NeZero e]
omit [CompleteSpace K] [NeZero e]

theorem GlobalTheory.WDivE.quotE_mem_A {f : K⟦X⟧} (hf : f ∈ A O K) : quotE l e f ∈ A O K := by sorry
