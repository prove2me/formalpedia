-- Prove2me | Theorems.hex_1b.hex_d0.Thm_GlobalTheory_K4_TopEta_over_iff
-- name    : GlobalTheory.K4.TopEta.over_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:46:51.07666+00:00
-- url     : https://prove2.me/theorems/1bd09ef8-c2ce-56d6-a6f8-6a7135abac35
-- title:
--   Top Eta: over iff
-- statement:
--   The Top Eta construction uses the over iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToK.lean#L96-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToK.lean#L96-L131

import Mathlib
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheoremStatement
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopEta
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl

theorem GlobalTheory.K4.TopEta.over_iff (X : Tower Ω ε) (M : ℕ) (B : ValuationSubring (topBar X M)) :
    letI := algPoly X (CongruenceSubgroup.Gamma M)
    Over (FunctionField.ringOfIntegers Ω (topL X M)).toSubring B ↔
      ∀ f : topL X M, ((f : X.K) = X.jK ∨ (f : X.K) ∈ Set.range (algebraMap Ω X.K)) →
        algebraMap (topL X M) (topBar X M) f ∈ B := by sorry
