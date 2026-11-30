-- Prove2me | Theorems.hex_37.hex_92.Thm_PositivityTheory_HtPt_Htat_Lie_isBaseChange_hom
-- name    : PositivityTheory.HtPt.Htat.Lie.isBaseChange_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:58.45495+00:00
-- url     : https://prove2.me/theorems/37922655-3bf5-5a55-a790-c7ca544c6ccf
-- title:
--   Lie: is Base Change hom
-- statement:
--   The Lie construction uses the is Base Change hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLieA.lean#L39-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLieA.lean#L39-L85

import Mathlib
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Lie
open TensorProduct

theorem PositivityTheory.HtPt.Htat.Lie.isBaseChange_hom {R A C P : Type} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    [Algebra A C] [IsScalarTower R A C] [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [Module.Finite A P] [Module.Projective A P]
    (hA : ∀ (φ : P →ₗ[R] A) (a : A) p, φ (a • p) = a * φ p)
    (hC : ∀ (φ : P →ₗ[R] C) (a : A) p, φ (a • p) = algebraMap A C a * φ p)
    (g : (P →ₗ[R] A) →ₗ[A] (P →ₗ[R] C)) (hg : ∀ φ p, g φ p = algebraMap A C (φ p)) : IsBaseChange C g := by sorry
