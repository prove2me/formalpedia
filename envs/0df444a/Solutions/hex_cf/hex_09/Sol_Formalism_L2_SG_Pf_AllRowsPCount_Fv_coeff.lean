-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.Fv_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:58:51.522825+00:00
-- url     : https://prove2.me/submissions/db5bb7df-1d19-4e97-8286-f3ef166fd965

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_c0.hex_c6.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_card_PJ
import Theorems.hex_9c.hex_66.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (kv : Σ k : Fin 2, D.nd.PlG k) (g : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
    (Fv P ψ kv).coeff g = if PJ D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * g * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) then
      (ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * g * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))))⁻¹ / (cJ D (D.host.g kv.1) : ℂ) else 0 := by
  haveI : Fact (D.host.g kv.1).Prime := ⟨D.host.g_prime kv.1⟩
  unfold Fv
  rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_one, inv_inv,
    ← mul_assoc, eJ_coeff, card_PJ]
end Formalism.L2.SG.Pf.AllRowsPCount
