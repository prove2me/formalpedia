-- Prove2me | solution 2 for GlobalTheory.IntShell.nabs_le_of_mem_cball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:53.332169+00:00
-- url     : https://prove2.me/submissions/ad38facd-35e7-4988-8b90-21272a8ae7f3

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFinite
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_SplitWeil_nabs_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IntShell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IntShell
theorem _root_.solution {u : kˣ} {y : k} (hy : y ≠ 0) (h : y ∈ cball u) :
    nabs k (Units.mk0 y hy) ≤ nabs k u := by
  rw [nabs_le_iff]; exact h
end GlobalTheory.IntShell
