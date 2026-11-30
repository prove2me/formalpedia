-- Prove2me | Theorems.hex_35.hex_ee.Thm_GlobalTheory_OrbDesc_finsum_comp_eq_ncard
-- name    : GlobalTheory.OrbDesc.finsum_comp_eq_ncard
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:30.464147+00:00
-- url     : https://prove2.me/theorems/35ee3b9e-9978-52e0-ba57-de2199eb0593
-- title:
--   Orb Desc: finsum comp eq ncard
-- statement:
--   The Orb Desc construction uses the finsum comp eq ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L27-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L27-L75

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.finsum_comp_eq_ncard {X Z : Type} (A : Set X) (φ : X → Z) (F : Z → ℂ)
    (hφ : ∀ z, {x | x ∈ A ∧ φ x = z}.Finite) :
    ∑ᶠ x, (if x ∈ A then F (φ x) else 0) = ∑ᶠ z, ({x | x ∈ A ∧ φ x = z}.ncard : ℂ) * F z := by sorry
