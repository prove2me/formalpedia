-- Prove2me | solution 1 for Formalism.L2.G.Pend.norm_tw_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:45.327062+00:00
-- url     : https://prove2.me/submissions/9049e002-24cc-4307-a247-e5ec192fa358

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_f1.hex_21.Thm_Formalism_L2_G_Pend_sig_pow_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (_root_.Formalism.L2.G.Pend.K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : X.G.P.W v) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    ‖tw X ℂ_[p] v s (algebraMap (X.G.P.W v) (X.G.P.Qq v) x)‖ ≤ 1 := by
  obtain ⟨y, hy⟩ := sig_pow_int X v s.val x
  show ‖E.iK (X.G.P.ι v ((X.G.P.σ v ^ s.val) (algebraMap (X.G.P.W v) (X.G.P.Qq v) x)))‖ ≤ 1
  rw [hy, (X.G.P.setting v).ι_comp]
  exact E.int _
end Formalism.L2.G.Pend
