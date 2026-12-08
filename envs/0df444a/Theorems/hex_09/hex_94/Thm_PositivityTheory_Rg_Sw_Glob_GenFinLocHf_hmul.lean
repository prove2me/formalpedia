-- Prove2me | Theorems.hex_09.hex_94.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocHf_hmul
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocHf.hmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:06:59.989213+00:00
-- url     : https://prove2.me/theorems/09948f6b-d582-5a90-952f-8471d72aae63
-- title:
--   Gen Fin Loc Hf: hmul
-- statement:
--   The Gen Fin Loc Hf construction uses the hmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/IntegralUnitCoefficients/IsIntUnit.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/IntegralUnitCoefficients/IsIntUnit.lean#L26-L31

import Definitions.hex_04.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_CompFinSigR
import Definitions.hex_97.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_IsIntUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU GlobalTheory.StdUnn IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocHf
open PositivityTheory.Rg.Sw.Glob.GenFinLocAH

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocHf.hmul {D : D7} {n : ℕ} (k : G D n) (v : GlobalTheory.FinPl.Pl D) :
    (mat k).map (GlobalTheory.FinPl.compAt D v) * (mat k⁻¹).map (GlobalTheory.FinPl.compAt D v) = 1 := by sorry
