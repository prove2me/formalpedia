-- Prove2me | Theorems.hex_3d.hex_0c.Thm_UpperTheory_A_isIntegral_rB_iff
-- name    : UpperTheory.A.isIntegral_rB_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:54:58.335812+00:00
-- url     : https://prove2.me/theorems/3d0c96fb-4689-5fd0-b525-134506f58e01
-- title:
--   A: is Integral r B iff
-- statement:
--   The A construction uses the is Integral r B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsIntegralRBIff.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsIntegralRBIff.lean#L19-L35

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_32.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteEtaleFunctionFieldIntegralClosureDifferentStatement
import Definitions.hex_2e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothSectionsInFunctionField
import Definitions.hex_50.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsSeparatedOfProj
import Definitions.hex_2f.hex_12.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsIntegralRBIff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open UpperTheory UpperTheory.A
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra k L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower k F K] [IsScalarTower k F L] [IsScalarTower k K L]
  [IsScalarTower F K L] {d : ℕ} (x : Fin (d + 1) → F) (I : Finset (Fin (d + 1)))

theorem UpperTheory.A.isIntegral_rB_iff (y : L) :
    IsIntegral (rA k x I) y ↔ IsIntegral (rB k K x I) y := by sorry
