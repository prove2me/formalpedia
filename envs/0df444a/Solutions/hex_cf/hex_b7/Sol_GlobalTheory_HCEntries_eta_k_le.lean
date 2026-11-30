-- Prove2me | solution 1 for GlobalTheory.HCEntries.eta_k_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:55:33.53161+00:00
-- url     : https://prove2.me/submissions/776be876-8a97-4ddb-aabd-a273ff557462

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_HCEntries_one_le_letterBlockLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HCEntries
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.HCEntries
theorem _root_.solution (h : SizeEta L) : L.etaSz ≤ L.sc.b ∧ (D.R.k : ℝ) ≤ L.sc.b := by
  obtain ⟨h1, h2, -⟩ := h
  have hk := one_le_k D
  have ht := one_le_letterBlockLength D
  have hf : (1 : ℝ) ≤ D.R.f := by
    have := one_le_n D
    unfold Ranks.f
    push_cast
    linarith
  have hk3 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) ^ 3 := le_self_pow₀ hk (by norm_num)
  have htf : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hf
  have hP : (D.R.k : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 :=
    hk3.trans (le_mul_of_one_le_left (by positivity) htf)
  rw [le_div_iff₀ (by linarith)] at h2
  constructor <;> nlinarith
end GlobalTheory.HCEntries
