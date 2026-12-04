-- Prove2me | Theorems.hex_38.hex_dc.Thm_GlobalTheory_GaugeShift_bilinearLogForm_eval_zero_right_eq_zero
-- name    : GlobalTheory.GaugeShift.bilinearLogForm_eval_zero_right_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:10:29.83713+00:00
-- url     : https://prove2.me/theorems/38dc0ad7-a5eb-5d28-9f36-a233723024d9
-- title:
--   Gauge Shift: bilinear Log Form eval zero right eq zero
-- statement:
--   The Gauge Shift construction uses the bilinear Log Form eval zero right eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BilinearLogFormEvalZeroRightEqZero.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BilinearLogFormEvalZeroRightEqZero.lean#L51-L53

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_c4.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddFirstSecond
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Theorems.hex_9a.hex_fb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_ev_bilL
import Theorems.hex_00.hex_1f.Thm_GlobalTheory_TwistCheck_balanced_iff
import Theorems.hex_9a.hex_bc.Thm_GlobalTheory_TwistCheck_bilL_mixed
import Theorems.hex_32.hex_9a.Thm_GlobalTheory_TwistCheck_cc_log
import Theorems.hex_ce.hex_77.Thm_GlobalTheory_TwistCheck_ev_bilL
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ef.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sub
import Theorems.hex_36.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_zeroFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeIntCut
open ReciprocityTheory.ChartRestriction.G.TB (dAct bilinPart dLin)
open GlobalTheory GlobalTheory.GaugeShift
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (CZ ev_sub ev_zeroFam logOf)
open Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix (bilL lg)
open GlobalTheory.TwistCheck (ev_bilL cc_log bilL_mixed balanced_iff)
variable {S : Type} [CommRing S] {d : ℕ}
variable [Algebra ℚ S]

theorem GlobalTheory.GaugeShift.bilinearLogForm_eval_zero_right_eq_zero (G : FGLaw S d) (c : Fin d → Fin d → S) : ev (n := 1) ![pt S d 0, 0] (bilL G c) = 0 := by sorry
