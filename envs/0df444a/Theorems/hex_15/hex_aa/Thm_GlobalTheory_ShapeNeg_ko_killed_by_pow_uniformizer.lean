-- Prove2me | Theorems.hex_15.hex_aa.Thm_GlobalTheory_ShapeNeg_ko_killed_by_pow_uniformizer
-- name    : GlobalTheory.ShapeNeg.ko_killed_by_pow_uniformizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:58.439445+00:00
-- url     : https://prove2.me/theorems/15aa3474-e703-48a7-9fde-11fd68ac98c7
-- title:
--   Shape Neg: ko killed by pow uniformizer
-- statement:
--   The Shape Neg construction uses the ko killed by pow uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FractionRingQuotKilledByPowUniformizer.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FractionRingQuotKilledByPowUniformizer.lean#L10-L25

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_46.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotKilledByPowUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ShapeNeg

theorem GlobalTheory.ShapeNeg.ko_killed_by_pow_uniformizer : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}, Irreducible ϖ →
    ∀ x : Formalism.NG.KO O, ∃ n : ℕ, ϖ ^ n • x = 0 := by sorry
