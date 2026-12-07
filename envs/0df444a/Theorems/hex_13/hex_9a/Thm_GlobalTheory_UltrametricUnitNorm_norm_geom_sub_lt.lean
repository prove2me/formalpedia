-- Prove2me | Theorems.hex_13.hex_9a.Thm_GlobalTheory_UltrametricUnitNorm_norm_geom_sub_lt
-- name    : GlobalTheory.UltrametricUnitNorm.norm_geom_sub_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:26.913499+00:00
-- url     : https://prove2.me/theorems/139ab482-032d-591a-aa51-f33dbe950c85
-- title:
--   Ultrametric Unit Norm: norm geom sub lt
-- statement:
--   The Ultrametric Unit Norm construction uses the norm geom sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L21-L30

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

theorem GlobalTheory.UltrametricUnitNorm.norm_geom_sub_lt {u : K} (hu : ‖u‖ = 1) (h : ‖u - 1‖ < 1) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, u ^ i) - (n : K)‖ < 1 := by sorry
