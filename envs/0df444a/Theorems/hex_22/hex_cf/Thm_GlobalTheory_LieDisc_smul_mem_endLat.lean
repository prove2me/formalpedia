-- Prove2me | Theorems.hex_22.hex_cf.Thm_GlobalTheory_LieDisc_smul_mem_endLat
-- name    : GlobalTheory.LieDisc.smul_mem_endLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:56.036226+00:00
-- url     : https://prove2.me/theorems/22cf5345-b4ae-58a8-be8b-5378afd55276
-- title:
--   Lie Disc: smul mem end Lat
-- statement:
--   The Lie Disc construction uses the smul mem end Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfIsIntegral.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfIsIntegral.lean#L87-L91

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.smul_mem_endLat {Λ : Submodule (𝓞 E) (Fin r → E)} {c : E} (hc : IsIntegral ℤ c)
    {Y : Matrix (Fin r) (Fin r) E} (hY : Y ∈ endLat Λ) : c • Y ∈ endLat Λ := by sorry
