-- Prove2me | Theorems.hex_36.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_hecke_ramified_zero_of_same_place
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.hecke_ramified_zero_of_same_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:57:28.031711+00:00
-- url     : https://prove2.me/theorems/369ab6e7-0628-52c6-aed1-5e1db18f39db
-- title:
--   Unramified Diagonal: hecke ramified zero of same place
-- statement:
--   The Unramified Diagonal construction uses the hecke ramified zero of same place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/HeckeRamifiedZeroOfMatchingsAndDu.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/HeckeRamifiedZeroOfMatchingsAndDu.lean#L13-L16

import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
import Definitions.hex_4a.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_UpMatch
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.hecke_ramified_zero_of_same_place (T : Forms0 D u) (hU : UpDiaSame0F T) (hD : DnDiaSame0F T) (hE : EDiaSame0F T)
    (h6 : DUFormulaLevelZero D u) : HeckeRamifiedLevelZero D u := by sorry
