-- Prove2me | solution 1 for Formalism.L2.G.Pend.norm_kapG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:25.224019+00:00
-- url     : https://prove2.me/submissions/1d903cc9-c249-4bca-a1fb-76c22812ad6f

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_f5.hex_df.Thm_Formalism_L2_G_Pend_gl_det_ne
import Theorems.hex_56.hex_6c.Thm_Formalism_L2_G_Pend_kapG_eq
import Theorems.hex_1d.hex_a7.Thm_Formalism_L2_G_Pend_pC_ne_zero
import Theorems.hex_68.hex_69.Thm_Formalism_L2_G_Pend_norm_tw
import Theorems.hex_85.hex_a9.Thm_Formalism_L2_G_Pend_prod_zpow_eq
import Theorems.hex_77.hex_bb.Thm_Formalism_L2_G_Pend_sum_sign_w
import Theorems.hex_4d.hex_7b.Thm_Formalism_L2_G_Pend_norm_unit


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
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    ‖kapG X ℂ_[p] j c γ‖ = 1 := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  have hr : ‖(p : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.2 pC_ne_zero
  rw [kapG_eq, norm_mul, norm_mul]
  have h1 : ‖chiC X ℂ_[p] j c γ‖ = 1 := norm_unit E.iK E.int _
  have h2 : ‖cA X ℂ_[p] j (gamAt X j c γ)‖ * ‖pP X ℂ_[p] j (gamAt X j c γ)‖ = 1 := by
    unfold cA pP
    rw [norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [norm_prod, norm_zpow]
    have h3 : ∀ s : Fin (X.G.P.n' v),
        ‖(tw X ℂ_[p] v s (gamAt X j c γ v :
          Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det) ^
            ((if IsOddPos s then -1 else 1) * X.w v (j + 1) s)‖ =
        ‖(p : ℂ_[p])‖ ^ (ordP (X.G.P.W v) p (gamAt X j c γ v :
          Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det *
            ((if IsOddPos s then -1 else 1) * X.w v (j + 1) s)) := by
      intro s
      rw [norm_zpow, norm_tw X E v s (gl_det_ne _), ← zpow_mul]
    rw [Finset.prod_congr rfl fun s _ => h3 s, prod_zpow_eq _ hr, ← Finset.mul_sum, sum_sign_w, ← zpow_add₀ hr]
    have : ∀ a b : ℤ, a * b + -(b * a) = 0 := fun a b => by ring
    rw [this, zpow_zero]
  rw [h1, one_mul, h2]
end Formalism.L2.G.Pend
