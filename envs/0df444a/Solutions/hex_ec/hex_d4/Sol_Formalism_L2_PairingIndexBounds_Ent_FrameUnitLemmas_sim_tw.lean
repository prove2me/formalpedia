-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.sim_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:36.682304+00:00
-- url     : https://prove2.me/submissions/7d90c905-ec7a-4fa2-adbe-e8c515370091

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_7d.hex_78.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_tw_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_cd.Thm_Formalism_L2_G_Pend_ordP_eq
import Theorems.hex_93.hex_b5.Thm_P2M_Formalism_L2_G_Pend_exists_eq_unit_mul_zpow__8257470933cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (Oc : Subring Kc)
namespace Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
theorem _root_.solution (hO : ∀ o : X.G.O, algebraMap X.G.Kf Kc (algebraMap X.G.O X.G.Kf o) ∈ Oc) (b : BX X)
    {x : X.G.P.Qq b.1} (hx : x ≠ 0) :
    Sim Oc (p : Kc) (algebraMap X.G.Kf Kc (X.G.P.ι b.1 ((X.G.P.σ b.1 ^ b.2.val) x))) (ordP (X.G.P.W b.1) p x) := by
  have hS := X.G.P.setting b.1
  have := hS.frac_alt
  obtain ⟨n, u, rfl⟩ := exists_eq_unit_mul_zpow₂ hS.p_unif hx
  rw [ordP_eq hS.p_unif]
  refine ⟨_, tw_int X Kc Oc hO b u, ?_, ?_⟩
  · have e : (algebraMap (X.G.P.W b.1) (X.G.P.Qq b.1) (u : X.G.P.W b.1))⁻¹ =
        algebraMap (X.G.P.W b.1) (X.G.P.Qq b.1) ((u⁻¹ : (X.G.P.W b.1)ˣ) : X.G.P.W b.1) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    rw [← map_inv₀, ← map_inv₀, ← map_inv₀, e]
    exact tw_int X Kc Oc hO b _
  · rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_natCast, map_natCast, map_natCast]
end Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
