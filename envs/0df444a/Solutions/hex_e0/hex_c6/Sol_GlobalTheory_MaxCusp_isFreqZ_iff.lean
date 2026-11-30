-- Prove2me | solution 1 for GlobalTheory.MaxCusp.isFreqZ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:41.579688+00:00
-- url     : https://prove2.me/submissions/9f2439b5-5686-4cdf-804e-d6987b6ffae3

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_57.hex_f6.Thm_GlobalTheory_MaxCusp_isHerm_of_mem_LZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution {g : ℕ} (χ : X.Ψ → Fin d → Fin d → ℂ) :
    IsFreqZ X g χ ↔ ∀ l ∈ latZ X d g, ∃ k : ℤ, form X χ l = k :=
  ⟨fun h l hl => h l.1 hl, fun h b hb => h ⟨b, isHerm_of_mem_LZ X hb⟩ hb⟩
end GlobalTheory.MaxCusp
