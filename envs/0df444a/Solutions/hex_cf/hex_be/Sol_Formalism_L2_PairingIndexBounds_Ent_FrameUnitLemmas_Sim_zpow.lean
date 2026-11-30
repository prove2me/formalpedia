-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:48.17033+00:00
-- url     : https://prove2.me/submissions/a407a82c-e912-414a-8250-c74b9356019d

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_ab.hex_96.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_congr
import Theorems.hex_9c.hex_5f.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_inv
import Theorems.hex_68.hex_68.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_70.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_pow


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
variable {Kc : Type} [Field Kc] (Oc : Subring Kc) (π : Kc)
variable {Oc π}
namespace Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
namespace Sim
theorem _root_.solution {x : Kc} {n : ℤ} (hx : Sim Oc π x n) (k : ℤ) : Sim Oc π (x ^ k) (k * n) := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hx.pow k
  | negSucc k =>
    rw [zpow_negSucc]
    exact (hx.pow (k + 1)).inv.congr (by rw [Int.negSucc_eq]; push_cast; ring)
end Sim
end Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
