-- Prove2me | solution 1 for GlobalTheory.SUCong.LevKer.red_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:26.774461+00:00
-- url     : https://prove2.me/submissions/99a99a58-e847-45ae-80a0-8284854247fa

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Theorems.hex_d2.hex_d5.Thm_GlobalTheory_SUCong_LevKer_mem_piIdeal_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevKer
variable {A : Type} [CommRing A]
namespace GlobalTheory.SUCong.LevKer
theorem _root_.solution (S : Subring A) (ϖ : A) (hϖ : ϖ ∈ S) (s : A) (hs : s ∈ S) :
    red S ϖ s = 0 ↔ ∃ t ∈ S, s = ϖ * t := by
  unfold red
  rw [dif_pos hs, Ideal.Quotient.eq_zero_iff_mem, mem_piIdeal_iff S ϖ hϖ]
end GlobalTheory.SUCong.LevKer
