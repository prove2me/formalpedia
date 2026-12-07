-- Prove2me | Theorems.hex_3a.hex_ce.Thm_GlobalTheory_UltrametricUnitNorm_eq_of_norm_sub_lt
-- name    : GlobalTheory.UltrametricUnitNorm.eq_of_norm_sub_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:25.333574+00:00
-- url     : https://prove2.me/theorems/3ace2be4-d100-5a72-820a-f4f55ca1586d
-- title:
--   Ultrametric Unit Norm: eq of norm sub lt
-- statement:
--   The Ultrametric Unit Norm construction uses the eq of norm sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L37-L57

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.UltrametricUnitNorm.eq_of_norm_sub_lt {m : ℕ} (hm : 0 < m) (hn : ‖(m : K)‖ = 1) {ζ η : K} (hζ : ζ ^ m = 1)
    (hη : η ^ m = 1) (h : ‖η - ζ‖ < 1) : η = ζ := by sorry
