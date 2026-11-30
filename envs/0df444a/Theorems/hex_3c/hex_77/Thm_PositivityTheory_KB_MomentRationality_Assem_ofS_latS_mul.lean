-- Prove2me | Theorems.hex_3c.hex_77.Thm_PositivityTheory_KB_MomentRationality_Assem_ofS_latS_mul
-- name    : PositivityTheory.KB.MomentRationality.Assem.ofS_latS_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:36.727681+00:00
-- url     : https://prove2.me/theorems/3c774056-1583-5f82-8526-9b03b39533c3
-- title:
--   Assem: of S lat S mul
-- statement:
--   The Assem construction uses the of S lat S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L52-L60

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]

theorem PositivityTheory.KB.MomentRationality.Assem.ofS_latS_mul {γ : Sp L N} (hγ : γ ∈ latS L N) (x : Sp L N) :
    ∃ δ : Gm L N, ofS L N (γ * x) = emb L N δ * ofS L N x := by sorry
