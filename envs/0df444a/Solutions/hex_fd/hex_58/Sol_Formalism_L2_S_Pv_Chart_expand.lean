-- Prove2me | solution 1 for Formalism.L2.S.Pv.Chart.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:54:42.31149+00:00
-- url     : https://prove2.me/submissions/f3456c58-4fb0-45e5-9540-294671ee3928

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_39.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartLaw
import Theorems.hex_8b.hex_1e.Thm_Formalism_L2_S_Pv_Chart_hJ_add
import Theorems.hex_b7.hex_46.Thm_Formalism_L2_S_Pv_Chart_span_expand
import Theorems.hex_7b.hex_84.Thm_Formalism_L2_S_Pv_Chart_hJ_fam
import Theorems.hex_0e.hex_a0.Thm_Formalism_L2_S_Pv_Chart_sub_mem_spanLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Chart
variable {n r : ℕ} (ε : Fin n → Bool)
variable (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
  (hdual : ∀ a b, hJ ε (f a) (e b) = if a = b then 1 else 0) (hfz : ∀ a, hJ ε (f a) z = 0)
include hdual
include hfz
namespace Formalism.L2.S.Pv.Chart
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : InS e z g) (b : Fin (r + 1)) :
    g *ᵥ fam e z b = fam e z b + ∑ c : Fin r, (if c.1 < b.1 then hJ ε (f c) (g *ᵥ fam e z b) else 0) • e c := by
  obtain ⟨hw, hw0⟩ := span_expand ε e f hdual b.1 _ (sub_mem_spanLt ε e f z hdual hfz hg b)
  have hgw : g *ᵥ fam e z b = fam e z b + (g - 1) *ᵥ fam e z b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hc : ∀ c : Fin r, (if c.1 < b.1 then hJ ε (f c) (g *ᵥ fam e z b) else 0) =
      hJ ε (f c) ((g - 1) *ᵥ fam e z b) := by
    intro c
    split_ifs with h
    · rw [hgw, hJ_add, hJ_fam ε e f z hdual hfz c b h, zero_add]
    · exact (hw0 c (not_lt.mp h)).symm
  simp_rw [hc]
  rw [← hw]
  exact hgw
end Formalism.L2.S.Pv.Chart
