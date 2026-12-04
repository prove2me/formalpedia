-- Prove2me | Theorems.hex_3b.hex_0f.Thm_Formalism_L2_Col_clS_int_of_div
-- name    : Formalism.L2.Col.clS_int_of_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:37:32.38322+00:00
-- url     : https://prove2.me/theorems/3b0fa66b-0a48-5cfc-aba9-936827c19c38
-- title:
--   Col: cl S int of div
-- statement:
--   The Col construction uses the cl S int of div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L390-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L390-L394

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}

theorem Formalism.L2.Col.clS_int_of_div (hq0 : (q : E) ≠ 0) {B : ℕ} {d : E} (h : IntAt P (d / (q : E) ^ B)) : IntAt P d := by sorry
