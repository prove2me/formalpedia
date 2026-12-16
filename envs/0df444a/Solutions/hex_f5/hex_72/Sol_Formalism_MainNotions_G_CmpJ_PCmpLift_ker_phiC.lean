-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLift.ker_phiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:38:46.267951+00:00
-- url     : https://prove2.me/submissions/af6886b7-bcd1-488c-bf61-28efe625ff31

import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Theorems.hex_e1.hex_fe.Thm_Formalism_MainNotions_G_CmpJ_PCmpLift_trN_inj
import Theorems.hex_6f.hex_4a.Thm_Formalism_L2_G_evInj_pf
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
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
theorem _root_.solution (S : StepIn M i hi G) (β : S.Ch) (γ0 : GL (Fin (D.R.N i)) D.host.E) : LinearMap.ker (phiC S β γ0) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun Q hQ => ?_
  have h1 : evC (Hc S β).P (S.loc β).rk S.pos (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (crdB (embT D) (S.loc β).B) Q = 0 :=
    LinearMap.ker_eq_bot'.1 (trN_inj D i hi γ0) _ hQ
  exact evInj_pf (J := gramN D i hi) (embT D) (Hc S β) (S.loc β) S.pos Q h1
end Formalism.MainNotions.G.CmpJ.PCmpLift
