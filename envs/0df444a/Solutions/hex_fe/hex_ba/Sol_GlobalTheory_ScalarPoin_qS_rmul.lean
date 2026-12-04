-- Prove2me | solution 1 for GlobalTheory.ScalarPoin.qS_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:50.323976+00:00
-- url     : https://prove2.me/submissions/1a618c7c-7cc9-4f1f-9486-0b21ba8f257a

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorel
import Theorems.hex_ff.hex_be.Thm_GlobalTheory_ScalarPoin_det_ratio_pow_mul_borel_eq_weight_prod
import Theorems.hex_4f.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Mx_rmul
import Theorems.hex_fd.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_Mx_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin
noncomputable section
namespace GlobalTheory.ScalarPoin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r) (k : ℕ) (x b : Frame X.Ψ r), b ∈ Bor X.Ψ r → qS X x0 k (rmul x b) = bchar (laS X k) b * qS X x0 k x := by
  intro E _ _ _ r X x0 k x b hb
  unfold qS bchar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [KU.Mx_rmul]
  exact det_ratio_pow_mul_borel_eq_weight_prod X k b hb τ _
end GlobalTheory.ScalarPoin
