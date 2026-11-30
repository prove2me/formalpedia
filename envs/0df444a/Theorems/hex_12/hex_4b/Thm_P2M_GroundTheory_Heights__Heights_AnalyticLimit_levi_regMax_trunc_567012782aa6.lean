-- Prove2me | Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:03.302127+00:00
-- url     : https://prove2.me/theorems/124bbafd-100d-572c-b844-b3a919f2978a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit levi reg Max trunc 567012782aa6: P2 M Ground Theory Heights  Heights Analytic Limit levi reg Max trunc 567012782aa6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit levi reg Max trunc 567012782aa6 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit levi reg Max trunc 567012782aa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncSmooth.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncSmooth.lean#L30-L67

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_24.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncSmooth
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_congr)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh pot_contDiffAt_two)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6 {D : ℕ} {O : Set (Fin D → ℂ)} (hO : IsOpen O) {f a : (Fin D → ℂ) → ℝ}
    {y : Fin D → ℂ} (hy : y ∈ O) (c : ℝ) {η : ℝ} (hη : 0 < η) (hf : ContDiffAt ℝ 2 f y)
    (ha : ContDiffOn ℝ 2 a O) (w : Fin D → ℂ) (h1 : 0 ≤ levi f y w)
    (h2 : 0 ≤ levi (fun z => f z + a z) y w) :
    0 ≤ levi (fun z => f z + (regMax η ![a z, c] - η)) y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«levi_regMax_trunc» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6
