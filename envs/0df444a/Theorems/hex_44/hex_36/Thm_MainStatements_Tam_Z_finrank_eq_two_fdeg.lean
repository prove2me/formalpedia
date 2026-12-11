-- Prove2me | Theorems.hex_44.hex_36.Thm_MainStatements_Tam_Z_finrank_eq_two_fdeg
-- name    : MainStatements.Tam.Z.finrank_eq_two_fdeg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:35:39.783703+00:00
-- url     : https://prove2.me/theorems/4436a164-0c75-511d-8922-3b4da19f65c0
-- title:
--   Z: finrank eq two fdeg
-- statement:
--   The Z construction uses the finrank eq two fdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/FormalDegreeRankTwo/FinrankEqTwoFdeg.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/FormalDegreeRankTwo/FinrankEqTwoFdeg.lean#L13-L17

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_d2.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FormalDegreeRankTwo_FinrankEqTwoFdeg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.Z

theorem MainStatements.Tam.Z.finrank_eq_two_fdeg (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Module.finrank ℚ E = 2 * fdeg E := by sorry
