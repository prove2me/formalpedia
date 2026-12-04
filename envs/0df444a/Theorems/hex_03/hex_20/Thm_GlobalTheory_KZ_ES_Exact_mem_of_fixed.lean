-- Prove2me | Theorems.hex_03.hex_20.Thm_GlobalTheory_KZ_ES_Exact_mem_of_fixed
-- name    : GlobalTheory.KZ.ES.Exact.mem_of_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:58:48.626428+00:00
-- url     : https://prove2.me/theorems/032003e5-1423-5c73-8c71-293f9b67b634
-- title:
--   Exact: mem of fixed
-- statement:
--   The Exact construction uses the mem of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L174-L182

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.Exact.mem_of_fixed {F E : Type} [Field F] [Field E] [Algebra F E] (L : IntermediateField F E)
    [FiniteDimensional F L] [IsGalois F L] (T : Subfield E) (hT : ∀ a : F, algebraMap F E a ∈ T) (y : L)
    (hy : ∀ τ : L ≃ₐ[F] L, (∀ x : L, (x : E) ∈ T → τ x = x) → τ y = y) : (y : E) ∈ T := by sorry
