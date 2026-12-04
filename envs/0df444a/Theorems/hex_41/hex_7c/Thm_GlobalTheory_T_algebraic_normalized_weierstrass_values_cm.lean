-- Prove2me | Theorems.hex_41.hex_7c.Thm_GlobalTheory_T_algebraic_normalized_weierstrass_values_cm
-- name    : GlobalTheory.T.algebraic_normalized_weierstrass_values_cm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:25.268694+00:00
-- url     : https://prove2.me/theorems/417cc11b-9bd0-5ea6-bc7e-4cf1971e71f7
-- title:
--   T: algebraic normalized weierstrass values cm
-- statement:
--   The T construction uses the algebraic normalized weierstrass values cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicNormalizedWeierstrassValuesCmStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicNormalizedWeierstrassValuesCmStatement.lean#L12-L13

import Mathlib
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCm
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_b7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCmStatement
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

theorem GlobalTheory.T.algebraic_normalized_weierstrass_values_cm : ∀ (L : PeriodPair) (β Ω : ℂ), MulStable L β → β.im ≠ 0 → Ω ^ 12 = latDisc L → IsAlgebraic ℚ (s2 L / Ω ^ 2) ∧ ∀ (M : ℕ) (P : ℂ), 0 < M → (M : ℂ) * P ∈ L.lattice → IsAlgebraic ℚ (L.weierstrassP P / Ω ^ 2) ∧ IsAlgebraic ℚ (L.derivWeierstrassP P / Ω ^ 3) := by sorry
