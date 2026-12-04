-- Prove2me | Theorems.hex_36.hex_f3.Thm_SameDiaZero_mulLat_one_GL
-- name    : SameDiaZero.mulLat_one_GL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:49:04.937354+00:00
-- url     : https://prove2.me/theorems/36f313da-84f3-5bb9-80cb-0b3fc9022650
-- title:
--   Same Dia Zero: mul Lat one GL
-- statement:
--   The Same Dia Zero construction uses the mul Lat one GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnramifiedSameDiagonal/EqualDiagonalEntriesAll.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnramifiedSameDiagonal/EqualDiagonalEntriesAll.lean#L15-L18

import Definitions.hex_45.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_MatchGen
import Definitions.hex_46.hex_92.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaFun
import Definitions.hex_00.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Definitions.hex_8e.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_EqualDiagonalEntriesAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SameDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix CrossDiaZero
variable {D : D7} {u : D.what₂.Word}

theorem SameDiaZero.mulLat_one_GL {n : ℕ} (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
    mulLat ((1 : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) L = L := by sorry
