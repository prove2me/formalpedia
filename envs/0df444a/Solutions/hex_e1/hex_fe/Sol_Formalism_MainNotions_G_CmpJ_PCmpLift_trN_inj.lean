-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLift.trN_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:23.257111+00:00
-- url     : https://prove2.me/submissions/efa37b07-737d-4a0b-ab2d-51c5384416b5

import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Theorems.hex_61.hex_7c.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foTrR_mul
import Theorems.hex_e4.hex_d0.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foTrR_one
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLift
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PCmpLift
theorem _root_.solution (D : D7) (i : ℕ) (hi : i ≤ D.R.m) (γ0 : GL (Fin (D.R.N i)) D.host.E) :
    LinearMap.ker (trN D i hi γ0) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun h hh => ?_
  funext z
  have h1 := congrFun hh (foTrR (embT D) γ0⁻¹ z)
  have h2 : foTrR (embT D) γ0 (foTrR (embT D) γ0⁻¹ z) = z := by
    rw [← foTrR_mul, mul_inv_cancel, foTrR_one]
  change (detF (cTw D i) _)⁻¹ * h (foTrR (embT D) γ0 (foTrR (embT D) γ0⁻¹ z)) = 0 at h1
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (detF_ne _ _))
end Formalism.MainNotions.G.CmpJ.PCmpLift
