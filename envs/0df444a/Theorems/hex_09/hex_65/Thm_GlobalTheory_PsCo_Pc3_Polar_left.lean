-- Prove2me | Theorems.hex_09.hex_65.Thm_GlobalTheory_PsCo_Pc3_Polar_left
-- name    : GlobalTheory.PsCo.Pc3.Polar.left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:04:40.600311+00:00
-- url     : https://prove2.me/theorems/09652a04-029d-5724-9d55-fb740601d9c6
-- title:
--   Polar: left
-- statement:
--   The Polar construction uses the left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDen.lean#L221-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDen.lean#L221-L240

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open ReciprocityTheory.ChartRestriction.DS (PCoord pmat Jac dk muCD cPQ polarM)
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.Polar
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.Polar.left (ε : Fin n → Bool) (μ : Measure (UJ ε)) (c : ℝ≥0) (hc : c ≠ 0) [IsFiniteMeasureOnCompacts μ]
    (h : μ = c • Measure.map (pol ε) (rho ε)) (f : UJ ε → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∫ g, f g ∂μ = ∫ B, (((c : ℝ) * den ε B : ℝ) : ℂ) * ∫ k : KG ε, f (k * eB ε B) ∂(muK ε) := by sorry
