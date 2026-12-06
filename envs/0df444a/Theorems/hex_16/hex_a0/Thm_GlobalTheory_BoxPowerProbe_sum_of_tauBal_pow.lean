-- Prove2me | Theorems.hex_16.hex_a0.Thm_GlobalTheory_BoxPowerProbe_sum_of_tauBal_pow
-- name    : GlobalTheory.BoxPowerProbe.sum_of_tauBal_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:58.653945+00:00
-- url     : https://prove2.me/theorems/16a087ab-efbc-51d1-8f79-a0d455560108
-- title:
--   Box Power Probe: sum of tau Bal pow
-- statement:
--   The Box Power Probe construction uses the sum of tau Bal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L124-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L124-L153

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe

theorem GlobalTheory.BoxPowerProbe.sum_of_tauBal_pow {D' : DegPre InhTate.R} {n : ℕ} (pD : IsPowDeg D' tatePre n) (a a' : ℤ → ℤ)
    (h : D'.TauBal (𝟙 _) (𝟙 _) (fun y => pD.xe.symm fun i => a (pD.xe y i))
      (fun y => pD.xe.symm fun i => a' (pD.xe y i))) (y y' : Fin n → ℤ) :
    ∑ i, a (y i) * y' i = ∑ i, y i * a' (y' i) := by sorry
