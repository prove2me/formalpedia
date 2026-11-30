-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:23.684129+00:00
-- url     : https://prove2.me/submissions/11a5a7b8-de72-47fc-a916-5811e11d3242

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h1 : rows_NDF Fm C1 X Y) (h2 : rows_DegF Fm C1 X Y) (h3 : rows_OneF Fm C1 X Y) :
    RowsF Fm C1 X Y := by
  intro Cg cb Cu cT CT C0 A
  obtain ⟨E1, hE1⟩ := h1 Cg cb Cu cT CT C0 A
  obtain ⟨E2, hE2⟩ := h2 Cg cb Cu cT CT C0 A
  obtain ⟨E3, hE3⟩ := h3 Cg cb Cu cT CT C0 A
  refine ⟨max E1 (max E2 E3), fun C hC => ?_⟩
  have hA := ((hE1 C (le_of_max_le_left hC)).and (hE2 C (le_of_max_le_left (le_of_max_le_right hC)))).and
    (hE3 C (le_of_max_le_right (le_of_max_le_right hC)))
  exact hA.mono fun C' Cl x i h hx u u' hH => ⟨h.1.1 hx u u' hH, h.1.2 hx u u' hH, h.2 hx u u' hH⟩
end Formalism.MainNotions.BridgeLemma₂
