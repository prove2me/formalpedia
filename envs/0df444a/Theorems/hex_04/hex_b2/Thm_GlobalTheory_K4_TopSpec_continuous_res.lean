-- Prove2me | Theorems.hex_04.hex_b2.Thm_GlobalTheory_K4_TopSpec_continuous_res
-- name    : GlobalTheory.K4.TopSpec.continuous_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:32:12.209394+00:00
-- url     : https://prove2.me/theorems/04b202d2-baa8-5fb9-8e3b-0b5d1abb3e8c
-- title:
--   Top Spec: continuous res
-- statement:
--   The Top Spec construction uses the continuous res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeClassEqKummerCharacterOfChosenRootFunctionFi.lean#L38-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeClassEqKummerCharacterOfChosenRootFunctionFi.lean#L38-L66

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_48.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorOfChar
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeEqZeroOfInert
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K4 GlobalTheory.KEdge GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopSpec
variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
open Polynomial
variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω]

theorem GlobalTheory.K4.TopSpec.continuous_res [Algebra.IsAlgebraic K Ω] :
    Continuous (AlgEquiv.restrictScalarsHom F : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[F] Ω)) := by sorry
