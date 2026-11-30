-- Prove2me | Theorems.hex_23.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_isHermitian_ofReal_smul_10b72f8c6d26
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_isHermitian_ofReal_smul_10b72f8c6d26
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:12.127998+00:00
-- url     : https://prove2.me/theorems/23d02cec-cb33-5891-af70-3c7575ce289c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison is Hermitian of Real smul 10b72f8c6d26: P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison is Hermitian of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison is Hermitian of Real smul 10b72f8c6d26 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison is Hermitian of Real smul 10b72f8c6d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L55-L58

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_isHermitian_ofReal_smul_10b72f8c6d26 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • A).IsHermitian := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RealGramComparison».«isHermitian_ofReal_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_isHermitian_ofReal_smul_10b72f8c6d26
