-- Prove2me | solution 1 for GlobalTheory.T.conj_skew_mem_productSpecialUnitaryLieAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:06.545133+00:00
-- url     : https://prove2.me/submissions/eeb56ada-a735-4933-90d5-d4e5d44c2976

import Mathlib
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSkewMemProductSpecialUnitaryLieAlgebra
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_ad.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSkewMemProductSpecialUnitaryLieAlgebraStatement
import Theorems.hex_92.hex_98.Thm_GlobalTheory_SUChartSection_conj_mem_realLie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (Y : X.Ψ → Matrix (Fin r) (Fin r) ℂ), (∀ τ a b, Y τ b a * ((sgn X.p0 (b : ℕ) : ℝ) : ℂ) + ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) * conj (Y τ a b) = 0) → (∀ τ a, Y τ a a = 0) → (fun τ => ((mat x τ * Y τ * (mat x τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ) : Fin r → Fin r → ℂ)) ∈ realLie X.Ψ X.Gm := by
  first | exact @GlobalTheory.SUChartSection.conj_mem_realLie | exact GlobalTheory.SUChartSection.conj_mem_realLie | (intros; apply GlobalTheory.SUChartSection.conj_mem_realLie <;> assumption)
end _root_.GlobalTheory.T
