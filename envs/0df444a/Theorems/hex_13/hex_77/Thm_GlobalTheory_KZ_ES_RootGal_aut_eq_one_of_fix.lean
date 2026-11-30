-- Prove2me | Theorems.hex_13.hex_77.Thm_GlobalTheory_KZ_ES_RootGal_aut_eq_one_of_fix
-- name    : GlobalTheory.KZ.ES.RootGal.aut_eq_one_of_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:31.824778+00:00
-- url     : https://prove2.me/theorems/1377c476-8fac-487c-8074-f05e71563490
-- title:
--   Root Gal: aut eq one of fix
-- statement:
--   The Root Gal construction uses the aut eq one of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L51-L67

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal

theorem GlobalTheory.KZ.ES.RootGal.aut_eq_one_of_fix {F E : Type} [Field F] [Field E] [Algebra F E] (S : Set E)
    (ρ : adjoin F S ≃ₐ[F] adjoin F S) (h : ∀ x : adjoin F S, (x : E) ∈ S → ρ x = x) : ρ = 1 := by sorry
