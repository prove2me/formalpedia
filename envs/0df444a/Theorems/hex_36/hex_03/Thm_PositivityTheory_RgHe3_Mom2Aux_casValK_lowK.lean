-- Prove2me | Theorems.hex_36.hex_03.Thm_PositivityTheory_RgHe3_Mom2Aux_casValK_lowK
-- name    : PositivityTheory.RgHe3.Mom2Aux.casValK_lowK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:03.099978+00:00
-- url     : https://prove2.me/theorems/36036e3e-cbfc-5701-b692-668faa87f4a1
-- title:
--   Mom2 Aux: cas Val K low K
-- statement:
--   The Mom2 Aux construction uses the cas Val K low K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L40-L44

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_8b.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_TraceSingleMoments_SecondMomentOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.Mom2Aux

theorem PositivityTheory.RgHe3.Mom2Aux.casValK_lowK {m : ℕ} (ε : Fin m → Bool) (μ : Fin m → ℝ) :
    casValK ε (lowK ε μ) - casVal μ = 2 * dot μ (rhoN ε) + nsq (rhoN ε) - nsq (rhoC ε) + nsq (rho m) := by sorry
