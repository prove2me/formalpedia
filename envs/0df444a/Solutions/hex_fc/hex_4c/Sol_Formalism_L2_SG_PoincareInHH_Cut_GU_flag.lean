-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:16:38.254535+00:00
-- url     : https://prove2.me/submissions/78889162-bc06-4c8b-837a-0a7a0b55530d

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Theorems.hex_fd.hex_ba.Thm_Formalism_L2_SG_Pf_unitaryCongruence_b_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {κ : X.B.I.Gf} (hκ : κ ∈ X.K2) :
    ∀ m, m ≤ D.R.k → ∀ w ∈ Gm X m, ((X.B.I.fmat κ - 1) ^ m) *ᵥ w ∈ Gm X 0 := by
  intro m
  induction m with
  | zero => intro _ w hw; rwa [pow_zero, one_mulVec]
  | succ m ih =>
    intro hm w hw
    rw [pow_succ, ← mulVec_mulVec]
    apply ih (Nat.le_of_succ_le hm)
    exact unitaryCongruence.b_step X.B.I X.B.g X.e0 X.z0 X.bw hκ.1 hκ.2 ⟨m, hm⟩ w hw
end Formalism.L2.SG.PoincareInHH.Cut.GU
