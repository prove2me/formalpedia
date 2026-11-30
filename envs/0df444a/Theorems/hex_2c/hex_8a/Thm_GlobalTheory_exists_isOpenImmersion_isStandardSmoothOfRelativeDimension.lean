-- Prove2me | Theorems.hex_2c.hex_8a.Thm_GlobalTheory_exists_isOpenImmersion_isStandardSmoothOfRelativeDimension
-- name    : GlobalTheory.exists_isOpenImmersion_isStandardSmoothOfRelativeDimension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T22:33:14.019199+00:00
-- url     : https://prove2.me/theorems/2c8a2b0d-faf8-4cd4-beed-28e23e175fcd
-- title:
--   Global Theory: exists is Open Immersion is Standard Smooth Of Relative Dimension
-- statement:
--   The Global Theory construction uses the exists is Open Immersion is Standard Smooth Of Relative Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsIsOpenImmersionIsStandardSmoothOfRelativeD.lean#L38-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsIsOpenImmersionIsStandardSmoothOfRelativeD.lean#L38-L61

import Mathlib
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory

theorem GlobalTheory.exists_isOpenImmersion_isStandardSmoothOfRelativeDimension {K : Type} [Field K]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (hf : SmoothOfRelativeDimension d f) (x : X) :
    ∃ (B : CommRingCat.{0}) (φ : CommRingCat.of K ⟶ B) (j : Spec B ⟶ X) (_ : IsOpenImmersion j)
      (y : Spec B), j y = x ∧ j ≫ f = Spec.map φ ∧
        φ.hom.IsStandardSmoothOfRelativeDimension d := by sorry
