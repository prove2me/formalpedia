-- Prove2me | solution 1 for GlobalTheory.T.fractionRingQuot_divisible_by_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:08.592929+00:00
-- url     : https://prove2.me/submissions/0857908d-e5d1-4355-890b-8f4b58214eca

import Mathlib
import Definitions.hex_d0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotDivisibleByUniformizer
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_ea.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotDivisibleByUniformizerStatement
import Theorems.hex_70.hex_b2.Thm_GlobalTheory_KO_divisible_by_uniformiser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}, Irreducible ϖ →
    ∀ x : Formalism.NG.KO O, ∃ y : Formalism.NG.KO O, ϖ • y = x := by
  first | exact @GlobalTheory.KO_divisible_by_uniformiser | exact GlobalTheory.KO_divisible_by_uniformiser | (intros; apply GlobalTheory.KO_divisible_by_uniformiser <;> assumption)
end _root_.GlobalTheory.T
