-- Prove2me | solution 1 for GlobalTheory.SkewTrace.conj_mem_Jd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:36:31.914807+00:00
-- url     : https://prove2.me/submissions/5fe78fbc-df19-4294-8d2a-7162a4244350

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
import Theorems.hex_15.hex_41.Thm_GlobalTheory_SkewTrace_mem_Jd_iff
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_SkewTrace_trace_conj
import Theorems.hex_c8.hex_97.Thm_GlobalTheory_SkewTrace_conj_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E
namespace GlobalTheory.SkewTrace
theorem _root_.solution (H : Host E) {y : E} (hy : y ∈ Jd E) : cj y ∈ Jd E := by
  rw [mem_Jd_iff] at hy ⊢
  intro b
  obtain ⟨m, hm⟩ := hy (H.bar b)
  refine ⟨m, ?_⟩
  rw [← trace_conj, map_mul, IsCMField.complexConj_apply_apply, conj_coe H, hm]
end GlobalTheory.SkewTrace
