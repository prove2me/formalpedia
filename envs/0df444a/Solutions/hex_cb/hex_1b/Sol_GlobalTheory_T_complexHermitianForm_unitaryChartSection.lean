-- Prove2me | solution 1 for GlobalTheory.T.complexHermitianForm_unitaryChartSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:14:55.182096+00:00
-- url     : https://prove2.me/submissions/86ea2698-0d9d-420c-88a7-b8038e92f1c9

import Mathlib
import Definitions.hex_fd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSection
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSectionStatement
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_SUChartSection_hermC_secM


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
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ {w : V (nd X)}, cpt X x w ∈ X.dom → ∀ (τ : X.Ψ) (u v : Fin r → ℂ), hermC τ.1 X.Gm (secM X x w τ *ᵥ u) (secM X x w τ *ᵥ v) = hermC τ.1 X.Gm u v := by
  first | exact @GlobalTheory.SUChartSection.hermC_secM | exact GlobalTheory.SUChartSection.hermC_secM | (intros; apply GlobalTheory.SUChartSection.hermC_secM <;> assumption)
end _root_.GlobalTheory.T
