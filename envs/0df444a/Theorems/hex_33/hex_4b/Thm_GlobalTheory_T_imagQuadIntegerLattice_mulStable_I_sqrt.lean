-- Prove2me | Theorems.hex_33.hex_4b.Thm_GlobalTheory_T_imagQuadIntegerLattice_mulStable_I_sqrt
-- name    : GlobalTheory.T.imagQuadIntegerLattice_mulStable_I_sqrt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:40:12.132212+00:00
-- url     : https://prove2.me/theorems/334bc373-daf7-5318-91d5-038215cc2771
-- title:
--   T: imag Quad Integer Lattice mul Stable I sqrt
-- statement:
--   The T construction uses the imag Quad Integer Lattice mul Stable I sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImagQuadIntegerLatticeMulStableISqrtStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImagQuadIntegerLatticeMulStableISqrtStatement.lean#L12-L13

import Mathlib
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrt
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_11.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.imagQuadIntegerLattice_mulStable_I_sqrt : ∀ (d : ℕ) (Λ : PeriodPair), 0 < d → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsIntLattice d Λ → MulStable Λ (Complex.I * (Real.sqrt d : ℝ)) ∧ (Complex.I * (Real.sqrt d : ℝ)).im ≠ 0 := by sorry
