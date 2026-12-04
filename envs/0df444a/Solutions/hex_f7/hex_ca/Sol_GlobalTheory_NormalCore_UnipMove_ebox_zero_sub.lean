-- Prove2me | solution 1 for GlobalTheory.NormalCore.UnipMove.ebox_zero_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:31:38.675155+00:00
-- url     : https://prove2.me/submissions/b12682b1-8bbe-4bae-a033-d467bbc27d4f

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_a8.hex_aa.Thm_GlobalTheory_NormalCore_UnipMove_mem_ebox_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.UnipMove
theorem _root_.solution {m l : ℕ} {ϖ : kˣ} {X Y : Matrix (Fin m) (Fin l) k} {r : Fin m → Fin l → ℕ}
    (hX : X ∈ ebox ϖ 0 r) (hY : Y ∈ ebox ϖ 0 r) : X - Y ∈ ebox ϖ 0 r := by
  rw [mem_ebox_zero] at *
  intro i j; exact Valuation.map_sub_le _ (hX i j) (hY i j)
end GlobalTheory.NormalCore.UnipMove
