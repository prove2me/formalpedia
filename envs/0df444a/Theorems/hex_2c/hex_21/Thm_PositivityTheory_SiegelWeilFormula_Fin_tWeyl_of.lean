-- Prove2me | Theorems.hex_2c.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Fin_tWeyl_of
-- name    : PositivityTheory.SiegelWeilFormula.Fin.tWeyl_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:05.454203+00:00
-- url     : https://prove2.me/theorems/2c21b6e8-934c-5327-baed-31431427ca1f
-- title:
--   Fin: t Weyl of
-- statement:
--   The Fin construction uses the t Weyl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdPre.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilStandard/SiegelWeilStdPre.lean#L16-L17

import Definitions.hex_0e.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdMid
import Definitions.hex_4e.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
import Definitions.hex_f8.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnipotentBorelTuples_BorelTupU
import Definitions.hex_c4.hex_91.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalWeilElements_TtSmul
import Definitions.hex_ed.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalWeilElements_ThetaW
import Definitions.hex_34.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_DarbouxAnti
import Definitions.hex_db.hex_7c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_KFinPolyOf
import Definitions.hex_e0.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOf
import Definitions.hex_74.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdPre
import Theorems.hex_1a.hex_52.Thm_PositivityTheory_SiegelWeilFormula_TW_tWeyl_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Fin

theorem PositivityTheory.SiegelWeilFormula.Fin.tWeyl_of (hP : TW.Poisson) : TWeyl := by sorry
