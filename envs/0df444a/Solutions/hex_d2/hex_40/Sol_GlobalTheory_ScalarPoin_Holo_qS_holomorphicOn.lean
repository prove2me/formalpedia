-- Prove2me | solution 1 for GlobalTheory.ScalarPoin.Holo.qS_holomorphicOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:32:30.05956+00:00
-- url     : https://prove2.me/submissions/af07515e-28e9-41b4-868a-2390f209725a

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOn
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_ScalarPoin_Holo_qS_differentiableOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin GlobalTheory.ScalarPoin.Holo
open Matrix
open scoped ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ScalarPoin.Holo
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r),
    IsOrth X x0 → ∀ k : ℕ, DifferentiableOn ℂ (qS X x0 k) X.dom :=
  fun _ _ _ _ _ X x0 ho k => qS_differentiableOn X x0 ho k
end GlobalTheory.ScalarPoin.Holo
