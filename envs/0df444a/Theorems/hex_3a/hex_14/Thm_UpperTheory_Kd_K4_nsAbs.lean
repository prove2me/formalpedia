-- Prove2me | Theorems.hex_3a.hex_14.Thm_UpperTheory_Kd_K4_nsAbs
-- name    : UpperTheory.Kd.K4.nsAbs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:58:00.368299+00:00
-- url     : https://prove2.me/theorems/3a14cb3d-f9af-5801-8cbe-951c6ad05c99
-- title:
--   K4: ns Abs
-- statement:
--   The K4 construction uses the ns Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/RelOfComap.lean#L326-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/RelOfComap.lean#L326-L389

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenTheoremStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZeroStatement
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjectiveStatement
import Definitions.hex_2f.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_RelOfComap
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial UniqueFactorizationMonoid
open scoped Matrix MatrixGroups
open UpperTheory.Kd.K4.Ns

theorem UpperTheory.Kd.K4.nsAbs :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (K' : Type) [Field K'] [Algebra K K'] [Algebra k[X] K'] [IsScalarTower k[X] K K'] [FiniteDimensional K K'] [IsGalois K K'] (m : ℕ) (f : K), 0 < m → f ≠ 0 →
      (∀ B : ValuationSubring K, (∀ p : k[X], algebraMap k[X] K p ∈ B) → ∃ c : K, c ≠ 0 ∧ B.valuation (f / c ^ m) = 1) →
      ∃ f' : K', f' ≠ 0 ∧ Algebra.norm K f' = f ∧
        ∀ B : ValuationSubring K', (∀ p : k[X], algebraMap k[X] K' p ∈ B) → ∃ c : K', c ≠ 0 ∧ B.valuation (f' / c ^ m) = 1 := by sorry
