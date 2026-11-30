-- Prove2me | Theorems.hex_3b.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_cX
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_cX
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:30:22.134162+00:00
-- url     : https://prove2.me/theorems/3bea158f-6db6-54d5-bd04-315efbeb15e5
-- title:
--   Pf: sx c X
-- statement:
--   The Pf construction uses the sx c X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean#L108-L109

import Definitions.hex_36.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpParamOfEquivZero
import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_cX {τ : Type} (i : τ) : MvPowerSeries.constantCoeff (MvPowerSeries.X i : MvPowerSeries τ (K0 p)) = 0 := by sorry
