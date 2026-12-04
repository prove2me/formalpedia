-- Prove2me | Theorems.hex_31.hex_3e.Thm_Formalism_L2_Col_cq_bd_mul
-- name    : Formalism.L2.Col.cq_bd_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:31.840548+00:00
-- url     : https://prove2.me/theorems/313e0c35-53e5-5b32-b10e-33bfd3e1ff33
-- title:
--   Col: cq bd mul
-- statement:
--   The Col construction uses the cq bd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L205-L209

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.cq_bd_mul {m1 m2 : ℕ} {x y : E} (hx : IntAt P ((q : E) ^ m1 * x)) (hy : IntAt P ((q : E) ^ m2 * y)) :
    IntAt P ((q : E) ^ (m1 + m2) * (x * y)) := by sorry
