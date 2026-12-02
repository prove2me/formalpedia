-- Prove2me | Theorems.hex_08.hex_55.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_monic_of_prefix_49dffcfb16a8
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_monic_of_prefix_49dffcfb16a8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:30.847637+00:00
-- url     : https://prove2.me/theorems/0855aebf-e172-5442-91ef-732a24abf3fe
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization exists monic of prefix 49dffcfb16a8: P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization exists
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization exists monic of prefix 49dffcfb16a8 construction uses the P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization exists monic of prefix 49dffcfb16a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L44-L58

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_monic_of_prefix_49dffcfb16a8 {d e n : ℕ} (h : e ≤ d)
    (A : Matrix (Fin d) (Fin n) ℂ) (P : Ideal (MvPolynomial (Fin n) ℂ))
    (hP : IsFiniteProjection P (A.submatrix (Fin.castLE h) id)) (j : Fin n) :
    ∃ f : Polynomial (MvPolynomial (Fin d) ℂ), f.Monic ∧
      f.eval₂ (pullback A).toRingHom (X j) ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«LinearNoetherNormalization».«exists_monic_of_prefix» := P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_exists_monic_of_prefix_49dffcfb16a8
