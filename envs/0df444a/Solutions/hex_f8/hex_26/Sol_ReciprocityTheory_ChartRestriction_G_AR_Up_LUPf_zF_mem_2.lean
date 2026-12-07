-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf.zF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T13:23:01.929518+00:00
-- url     : https://prove2.me/submissions/f5b816ac-8d19-43e5-9b8a-aa1270781779

import Definitions.hex_94.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfA
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_96.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfB
import Theorems.hex_b5.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_bF_mem
import Theorems.hex_05.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_split_eq
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
variable {X x0}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
theorem _root_.solution (hx0 : IsOrth X x0) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (hΔ : DeltaF X x0 x ≠ 0) :
    zF X x0 x ∈ OmF X x0 := by
  have hb := bF_mem hx hΔ
  have hsplit := split_eq hx0 x
  show cpt X x0 (zF X x0 x) ∈ X.dom
  have h1 : cpt X x0 (zF X x0 x) = rmul x (ExtFPf.invF X (bF X x0 x)) := by
    calc cpt X x0 (zF X x0 x)
        = rmul (rmul (cpt X x0 (zF X x0 x)) (bF X x0 x)) (ExtFPf.invF X (bF X x0 x)) := by
          rw [ExtFPf.rmul_assoc X, ExtFPf.rmul_invF X hb, ExtFPf.rmul_oneF X]
      _ = rmul x (ExtFPf.invF X (bF X x0 x)) := by rw [← hsplit]
  rw [h1]
  exact OrthogonalFrameDomain.rmul_mem_dom X hx (ExtFPf.invF_mem X hb)
end ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
