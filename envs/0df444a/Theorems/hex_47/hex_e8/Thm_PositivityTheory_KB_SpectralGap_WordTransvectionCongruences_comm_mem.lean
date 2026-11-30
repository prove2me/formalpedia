-- Prove2me | Theorems.hex_47.hex_e8.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_comm_mem
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.comm_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:13:10.230301+00:00
-- url     : https://prove2.me/theorems/47e8e1c5-b2ce-53a4-83e5-62b6b1c0ba79
-- title:
--   Word Transvection Congruences: comm mem
-- statement:
--   The Word Transvection Congruences construction uses the comm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L68-L96

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.comm_mem {G : Subgroup (SpecialLinearGroup (Fin N) L)} {i j k : Fin N} (hik : i ≠ k) (hkj : k ≠ j)
    (hij : i ≠ j) {a b : L} (ha : SpecialLinearGroup.transvection hik a ∈ G)
    (hb : SpecialLinearGroup.transvection hkj b ∈ G) : SpecialLinearGroup.transvection hij (a * b) ∈ G := by sorry
