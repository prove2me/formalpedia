-- Prove2me | solution 1 for GlobalTheory.TwV.Model.xiPt_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:41.666895+00:00
-- url     : https://prove2.me/submissions/38078375-f8af-496c-959b-588c71e2828e

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Theorems.hex_77.hex_8e.Thm_GlobalTheory_TwV_Model_cosetOf_rep
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
theorem _root_.solution (H : AdTie A dtU a) (i : ℕ) (hi : i + 1 ≤ D.R.m) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
    (z : HomE t.X.E (D.R.N i) (D.R.N (i + 1))) :
    t.seam.σ₀ (xiPt A i hi ((St i _).chOf c) ((St (i + 1) hi).chOf c') (A.pt i (Nat.le_of_succ_le hi) c) (A.pt (i + 1) hi c') z) =
      (t.rd u μ).Xi i c c' z := by
  unfold xiPt
  split_ifs with h₁ h₂
  · rw [H.chain.2.2.1 i h₁ c c' z]
  · subst h₂
    rw [H.chain.2.2.2.1 c c' z, ← cosetOf_rep H c']
  · have h₃ : i = t.m2 + 1 := by
      have := m_eq t μ
      omega
    subst h₃
    rw [H.chain.2.2.2.2.1.2 c c' z, ← cosetOf_rep H c]
end GlobalTheory.TwV.Model
