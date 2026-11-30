-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.KO_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:43.269131+00:00
-- url     : https://prove2.me/submissions/7bc6db04-6a64-4873-81e5-c54de3bf6efb

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_4d.hex_b4.Thm_PositivityTheory_Rg_Ming_BallA_KO_entry
import Theorems.hex_51.hex_c6.Thm_PositivityTheory_Rg_Ming_BallA_left_le
import Theorems.hex_40.hex_1c.Thm_PositivityTheory_Rg_Ming_BallA_right_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution {c : kˣ} {h : GL (Fin n) k} (hh : h ∈ KO k (Fin n)) {g : GL (Fin r) k} (hg : g ∈ KO k (Fin r))
    {x x₀ : Matrix (Fin n) (Fin r) k} (hx : x ∈ ballM c x₀) :
    h.val * x * g.val ∈ ballM c (h.val * x₀ * g.val) := by
  intro i l
  have e : h.val * x * g.val - h.val * x₀ * g.val = h.val * (x - x₀) * g.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [← Matrix.sub_apply, e]
  exact right_le _ _ (left_le _ _ (KO_entry hh) (fun i l => by rw [Matrix.sub_apply]; exact hx i l))
    (KO_entry hg) i l
end PositivityTheory.Rg.Ming.BallA
