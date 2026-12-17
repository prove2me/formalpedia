-- Prove2me | Theorems.hex_3a.hex_ff.Thm_GlobalTheory_ChernCalc_FrameChange_mdbar_zero_of_holo
-- name    : GlobalTheory.ChernCalc.FrameChange.mdbar_zero_of_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:04:22.097824+00:00
-- url     : https://prove2.me/theorems/3aff2fb5-0c82-5778-a917-fa96e99ef06e
-- title:
--   Frame Change: mdbar zero of holo
-- statement:
--   The Frame Change construction uses the mdbar zero of holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdbarZeroOfHolo.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdbarZeroOfHolo.lean#L63-L68

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdbarZeroOfHolo
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.HermFrame
open scoped Matrix ContDiff
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.FrameChange
variable {n : ℕ} {r : Type} [Fintype r] {T : V n → Matrix r r ℂ} {v : V n}

theorem GlobalTheory.ChernCalc.FrameChange.mdbar_zero_of_holo (h : ∀ a b, ∀ᶠ x in 𝓝 v, DifferentiableAt ℂ (fun u => T u a b) x) :
    ∀ᶠ x in 𝓝 v, ∀ η, mdbar T x η = 0 := by sorry
