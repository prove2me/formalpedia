-- Prove2me | solution 1 for GlobalTheory.PolFan.restr_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:56:57.076347+00:00
-- url     : https://prove2.me/submissions/b8da383c-3c77-47b5-ab5d-9d73c2e87ee1

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Theorems.hex_a9.hex_f3.Thm_GlobalTheory_LocM_InvFun_eval_equiv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable (O : Type) [CommRing O] [Module.Finite ℤ O]
variable {O}
namespace GlobalTheory.PolFan
theorem _root_.solution (φ : InvFun ℤ) (σ : O ≃+* O) (n : ℕ) (B : (Fin n → O) → (Fin n → O) → ℝ) :
    (restr O φ).toFun n (fun a b => B (fun i => σ (a i)) (fun i => σ (b i))) = (restr O φ).toFun n B := by
  let e : (Fin n → O) ≃ₗ[ℤ] (Fin n → O) :=
    AddEquiv.toIntLinearEquiv (AddEquiv.piCongrRight fun _ => σ.toAddEquiv)
  exact φ.eval_equiv e B
end GlobalTheory.PolFan
