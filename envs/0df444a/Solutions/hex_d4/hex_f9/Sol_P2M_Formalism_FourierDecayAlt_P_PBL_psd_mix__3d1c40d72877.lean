-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBL_psd_mix__3d1c40d72877
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:30.276495+00:00
-- url     : https://prove2.me/submissions/99ce3369-3f31-449a-84bf-9d6f8fb4ecc8

import Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos
import Theorems.hex_b7.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBL_loe_congr
import Theorems.hex_f3.hex_ac.Thm_Formalism_FourierDecayAlt_P_PBL_loe_diag
import Theorems.hex_d5.hex_77.Thm_Formalism_FourierDecayAlt_P_PBL_loe_smul
import Theorems.hex_4e.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBL_loe_sum
import Theorems.hex_89.hex_4a.Thm_Formalism_FourierDecayAlt_P_PBL_loe_zero_of_psd
import Theorems.hex_f9.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBL_psd_of_loe_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}
theorem solution {N : Type} [Fintype N] (Y : Finset α) (ω : α → ℝ) (θ κ : N → ℝ) (hθ : ∀ n, 0 ≤ θ n)
    (hκ : ∀ n, 0 ≤ κ n) (Kn : N → α → α → ℂ) (hK : ∀ n, TB.PSDOn Y (Kn n)) :
    TB.PSDOn Y (fun P Q => ∑ n, (θ n : ℂ) * ((ω P : ℂ) * (ω Q : ℂ) * ((κ n : ℂ) * Kn n P Q))) := by
  have h := loe_sum (Finset.univ : Finset N) (Y := Y) (A := fun _ _ _ => (0 : ℂ))
    (B := fun n P Q => (θ n : ℂ) * ((ω P : ℂ) * (ω Q : ℂ) * ((κ n : ℂ) * Kn n P Q))) fun n _ => by
      have h1 := loe_diag ω (loe_smul (θ n * κ n) (mul_nonneg (hθ n) (hκ n)) (loe_zero_of_psd (hK n)))
      exact loe_congr (fun x _ y _ => by simp) (fun x _ y _ => by push_cast; ring) h1
  exact psd_of_loe_zero (loe_congr (fun x _ y _ => by simp) (fun x _ y _ => rfl) h)
