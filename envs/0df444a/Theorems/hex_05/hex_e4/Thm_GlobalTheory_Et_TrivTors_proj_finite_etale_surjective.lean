-- Prove2me | Theorems.hex_05.hex_e4.Thm_GlobalTheory_Et_TrivTors_proj_finite_etale_surjective
-- name    : GlobalTheory.Et.TrivTors.proj_finite_etale_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:48:02.05996+00:00
-- url     : https://prove2.me/theorems/05e48f9e-2579-4666-aa02-1dbf7f6d9c66
-- title:
--   Triv Tors: proj finite etale surjective
-- statement:
--   The Triv Tors construction uses the proj finite etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L51-L59

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors

theorem GlobalTheory.Et.TrivTors.proj_finite_etale_surjective :
    ∀ (n : ℕ), n ≠ 0 → ∀ (V : Scheme.{0}), IsFinite (proj n V) ∧ Etale (proj n V) ∧ Surjective (proj n V) := by sorry
