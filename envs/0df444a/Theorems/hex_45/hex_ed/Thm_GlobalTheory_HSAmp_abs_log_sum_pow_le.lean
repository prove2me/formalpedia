-- Prove2me | Theorems.hex_45.hex_ed.Thm_GlobalTheory_HSAmp_abs_log_sum_pow_le
-- name    : GlobalTheory.HSAmp.abs_log_sum_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:42.979882+00:00
-- url     : https://prove2.me/theorems/45ed71e9-958e-5a98-ac51-4ed98edea0dc
-- title:
--   HSAmp: abs log sum pow le
-- statement:
--   The HSAmp construction uses the abs log sum pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyLogSumWeightUniformlyBounded.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyLogSumWeightUniformlyBounded.lean#L12-L39

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHermSectionValueMulConjAndNormBounded
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionProperties
import Definitions.hex_17.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyLogSumWeightUniformlyBounded
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.abs_log_sum_pow_le {D : ℕ} (v : Fin (D + 1) → ℝ) (hv : ∀ l, 0 ≤ v l) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (hvM : ∀ l, v l ≤ M) (hvm : ∃ l, m ≤ v l) {e n : ℕ} (he : 0 < e) (hn : 1 ≤ n) :
    |((e : ℝ) * n)⁻¹ * Real.log (∑ l, v l ^ (2 * n))| ≤ Real.log (D + 1) + 2 * Real.log M + 2 * |Real.log m| := by sorry
