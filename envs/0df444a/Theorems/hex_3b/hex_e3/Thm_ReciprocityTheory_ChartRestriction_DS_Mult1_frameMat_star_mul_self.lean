-- Prove2me | Theorems.hex_3b.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_frameMat_star_mul_self
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.frameMat_star_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:05:37.104048+00:00
-- url     : https://prove2.me/theorems/3be334ef-bef3-5456-bc41-e7520935c82c
-- title:
--   Mult1: frame Mat star mul self
-- statement:
--   The Mult1 construction uses the frame Mat star mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JFrameA.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JFrameA.lean#L25-L28

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_97.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JFrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.frameMat_star_mul_self (t : ℂ) : star t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by sorry
