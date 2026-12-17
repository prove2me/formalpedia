-- Prove2me | Theorems.hex_2a.hex_16.Thm_MainStatements_Tam_N_factor_lower
-- name    : MainStatements.Tam.N.factor_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:52:44.485969+00:00
-- url     : https://prove2.me/theorems/2a16809e-2752-5822-9b54-6be7f66b025c
-- title:
--   N: factor lower
-- statement:
--   The N construction uses the factor lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/UpperFactors/FactorUpper.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/UpperFactors/FactorUpper.lean#L18-L25

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_e9.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_UpperFactors_FactorUpper
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.N

theorem MainStatements.Tam.N.factor_lower (r i : ℕ) (hi : i < r) :
    ((r : ℝ) ^ r)⁻¹ ≤ 2 * Real.pi ^ (i + 1) / (i.factorial : ℝ) := by sorry
