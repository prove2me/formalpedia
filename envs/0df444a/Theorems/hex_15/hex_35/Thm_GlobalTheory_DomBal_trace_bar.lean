-- Prove2me | Theorems.hex_15.hex_35.Thm_GlobalTheory_DomBal_trace_bar
-- name    : GlobalTheory.DomBal.trace_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:09.977373+00:00
-- url     : https://prove2.me/theorems/15356d0d-77f0-5b87-b68b-9ce6d2abf3a2
-- title:
--   Dom Bal: trace bar
-- statement:
--   The Dom Bal construction uses the trace bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L394-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L394-L397

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
import Theorems.hex_4f.hex_50.Thm_GlobalTheory_HostModel_trace_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal

theorem GlobalTheory.DomBal.trace_bar {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (z : 𝓞 E) :
    Algebra.trace ℤ (𝓞 E) (H.bar z) = Algebra.trace ℤ (𝓞 E) z := by sorry
