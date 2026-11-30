-- Prove2me | Theorems.hex_1e.hex_6e.Thm_UpperTheory_V_Ws_Po_psFin
-- name    : UpperTheory.V.Ws.Po.psFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:51.532132+00:00
-- url     : https://prove2.me/theorems/1e6e3723-db9c-520e-aba2-1e6edc2f8a4d
-- title:
--   Po: ps Fin
-- statement:
--   The Po construction uses the ps Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/PsFinEv.lean#L7-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/PsFinEv.lean#L7-L59

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
import Definitions.hex_9f.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_FinPow
import Definitions.hex_1b.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_PsFinEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.Ws.Po.psFin :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] (B : Type) [CommRing B] [Algebra O B] [IsCO O B] [IsDomain B], (∀ a ∈ maximalIdeal O, algebraMap O B a = 0) →
      ∀ t ∈ maximalIdeal B, t ≠ 0 → ∀ n : ℕ, maximalIdeal B ^ n ≤ Ideal.span {t} →
      ∃ φ : PowerSeries (ResidueField O) →+* B, Function.Injective φ ∧ φ.Finite ∧ φ PowerSeries.X = t ∧
        ∀ a : O, φ (PowerSeries.C (residue O a)) = algebraMap O B a := by sorry
