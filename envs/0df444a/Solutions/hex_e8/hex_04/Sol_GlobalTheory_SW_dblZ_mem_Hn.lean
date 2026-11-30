-- Prove2me | solution 1 for GlobalTheory.SW.dblZ_mem_Hn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:39.160862+00:00
-- url     : https://prove2.me/submissions/f89d752b-1a6c-4596-9e09-1b2fcd538cc9

import Mathlib
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_SW_DblPoint_det_aLin_ne_zero
import Theorems.hex_a6.hex_cc.Thm_GlobalTheory_SW_DblPoint_aLin_swap
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_SW_DblPoint_det_aAnti_ne_zero
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_SW_DblPoint_dblZ_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, IsType X.Ψ ∧ dblZ X x₁ x₂ ∈ Hn X.Ψ r ∧ ∀ τ, (aLin X x₁ x₂ τ).det ≠ 0 ∧ (aAnti X x₁ x₂ τ).det ≠ 0 ∧ aLin X x₂ x₁ τ = (aAnti X x₁ x₂ τ).map conj :=
  fun _ _ _ _ _ X x₁ h₁ x₂ h₂ => ⟨X.cmType, DblPoint.dblZ_mem h₁ h₂, fun τ =>
    ⟨DblPoint.det_aLin_ne_zero h₁ h₂ τ, DblPoint.det_aAnti_ne_zero h₁ h₂ τ,
      DblPoint.aLin_swap X x₁ x₂ τ⟩⟩
end GlobalTheory.SW
