-- Prove2me | solution 1 for GlobalTheory.SkewTrace.Jd_not_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:54.121736+00:00
-- url     : https://prove2.me/submissions/3b0f0c3d-d036-4815-a5cc-88d6a5f8e608

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
import Theorems.hex_51.hex_a3.Thm_GlobalTheory_SkewTrace_Jd_ne_zero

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
theorem _root_.solution {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) : ¬ Jd E ≤ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by
  intro h
  have h1 : 1 * Jd E ≤ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by rwa [one_mul]
  have h2 := mul_le_mul' h1 (le_refl (Jd E)⁻¹)
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ Jd_ne_zero, mul_one, mul_one, ← FractionalIdeal.coeIdeal_top,
    FractionalIdeal.coeIdeal_le_coeIdeal] at h2
  have h1 := h2
  exact hP (top_le_iff.1 h1)
end GlobalTheory.SkewTrace
