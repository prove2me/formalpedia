-- Prove2me | Theorems.hex_3e.hex_b5.Thm_GlobalTheory_cubeComplex_grCube_exactAt_of_finite
-- name    : GlobalTheory.cubeComplex_grCube_exactAt_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:25:38.224975+00:00
-- url     : https://prove2.me/theorems/3eb5d808-ed27-49e3-8092-8ad0148ed912
-- title:
--   Global Theory: cube Complex gr Cube exact At of finite
-- statement:
--   The Global Theory construction uses the cube Complex gr Cube exact At of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CubeComplexGradedModuleExactAtOfLargeDegree.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CubeComplexGradedModuleExactAtOfLargeDegree.lean#L38-L46

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_c9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGrFreeFiniteAndExactAt
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory

theorem GlobalTheory.cubeComplex_grCube_exactAt_of_finite :
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] [IsNoetherianRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
      [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ]
      [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M →
      ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → ∀ p, (cubeComplex (grCube ι ℳ n)).ExactAt p := by sorry
