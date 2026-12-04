-- Prove2me | Theorems.hex_30.hex_b6.Thm_Formalism_L2_Col_clS_chArg_add
-- name    : Formalism.L2.Col.clS_chArg_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:18.714503+00:00
-- url     : https://prove2.me/theorems/30b6a67a-af31-5cd5-af60-7cbebd56c521
-- title:
--   Col: cl S ch Arg add
-- statement:
--   The Col construction uses the cl S ch Arg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L350-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L350-L359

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

theorem Formalism.L2.Col.clS_chArg_add (x z : HomE E (n' + (c + 1)) (n + c)) :
    Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (x + z) =
      Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) x + Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) z := by sorry
