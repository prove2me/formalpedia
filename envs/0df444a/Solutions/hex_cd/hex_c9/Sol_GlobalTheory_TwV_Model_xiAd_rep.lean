-- Prove2me | solution 1 for GlobalTheory.TwV.Model.xiAd_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:05.163846+00:00
-- url     : https://prove2.me/submissions/4a5e18bb-ea96-4c9f-ade2-86d92bd44aab

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Theorems.hex_f0.hex_8c.Thm_GlobalTheory_TwV_Model_isPtAd_rep
import Theorems.hex_f8.hex_c2.Thm_GlobalTheory_TwV_Model_xiPt_rep
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Model
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}
namespace GlobalTheory.TwV.Model
theorem _root_.solution (H : AdTie A dtU a) (i : ℕ) (hi : i + 1 ≤ D.R.m) (hA : PtAway A a i hi)
    (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) (z : HomE D.host.E (D.R.N i) (D.R.N (i + 1))) :
    xiAd A a i hi ((St i _).chOf c) ((St (i + 1) hi).chOf c') ((St i _).y c) ((St (i + 1) hi).y c') z =
      (t.rd u μ).Xi i c c' (seamHom t.seam (inFr
        (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) (A.crd i (Nat.le_of_succ_le hi)))
        (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) (A.crd (i + 1) hi)) z)) := by
  have h₁ := isPtAd_rep H i (Nat.le_of_succ_le hi) c
  have h₂ := isPtAd_rep H (i + 1) hi c'
  unfold xiAd
  split
  · next h =>
    rw [hA _ _ _ _ _ _ _ _ _ _ h₁ h₂ h.1.choose_spec h.2.choose_spec (fun _ _ => ⟨rfl, rfl⟩)]
    exact xiPt_rep H i hi c c' _
  · next h => exact absurd ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ h
end GlobalTheory.TwV.Model
