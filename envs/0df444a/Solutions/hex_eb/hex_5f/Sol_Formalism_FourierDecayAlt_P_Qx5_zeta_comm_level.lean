-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.zeta_comm_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:42:46.444118+00:00
-- url     : https://prove2.me/submissions/789ea9fa-8a9b-45c3-b53e-efc498cb9297

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_40.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx5_zb_eq
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_Qx5_comRule_zeta
import Theorems.hex_d0.hex_ee.Thm_Formalism_FourierDecayAlt_P_Qx5_comRule_zb
import Theorems.hex_20.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx5_capelli_two_swap_left
import Theorems.hex_08.hex_93.Thm_Formalism_FourierDecayAlt_P_Qx5_capelli_two_swap_right
import Theorems.hex_1f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx5_capelli_two_same_left
import Theorems.hex_1f.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx5_ch_rule
import Theorems.hex_7e.hex_a7.Thm_Formalism_FourierDecayAlt_P_Qx5_capelli_two_commutation_rule
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
variable {c : Mx k r → ℂ} {g : Mx k r} {ρ κ : Fin (mdim k r i) → ℂ} {s d : ℂ}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hD : IsOpen D) {f : Mx k r → E} (hf : SmoothLev k r i D f)
    {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) (Y : ℂ) :
    tL k r z z' i Y 1 0 (fun x => zetaL k r z z' i x • f x) g =
        zetaL k r z z' i g • tL k r z z' i Y 1 0 f g - tL k r z z' i Y 1 1 f g ∧
    tL k r z z' i Y 1 1 (fun x => zetaL k r z z' i x • f x) g = zetaL k r z z' i g • tL k r z z' i Y 1 1 f g ∧
    tL k r z z' i Y 0 1 (fun x => zetaL k r z z' i x • f x) g = zetaL k r z z' i g • tL k r z z' i Y 0 1 f g ∧
    tL k r z z' i Y 0 1 (fun x => star (zetaL k r z z' i x) • f x) g =
        star (zetaL k r z z' i g) • tL k r z z' i Y 0 1 f g + tL k r z z' i Y 1 1 f g ∧
    tL k r z z' i Y 1 0 (fun x => star (zetaL k r z z' i x) • f x) g =
        star (zetaL k r z z' i g) • tL k r z z' i Y 1 0 f g ∧
    tL k r z z' i Y 1 1 (fun x => star (zetaL k r z z' i x) • f x) g =
        star (zetaL k r z z' i g) • tL k r z z' i Y 1 1 f g := by
  set η : Fin (mdim k r i) → ℂ := fun a => ybv k r z i g a with hη
  set y : Fin (mdim k r i) → ℂ := fun b => yv k r z i g b with hy
  set x : Fin (mdim k r i) → ℂ := xv k r z' i with hx
  set ξ : Fin (mdim k r i) → ℂ := xbv k r z' i with hξ
  set u : ℂ := uC k r i Y with hu
  have t01 : ∀ h : Mx k r → E, tL k r z z' i Y 0 1 h g = -ch k r i η x (u - 1) h g := fun _ => rfl
  have t10 : ∀ h : Mx k r → E, tL k r z z' i Y 1 0 h g = -ch k r i ξ y u h g := fun _ => rfl
  have t11 : ∀ h : Mx k r → E, tL k r z z' i Y 1 1 h g = -ch2 k r i η ξ y x (u - 1) h g := fun _ => rfl
  have R1 : ComRule k r i D E (zetaL k r z z' i) g η x 1 1 := comRule_zeta z z' hD hg
  have R2 : ComRule k r i D E (zbF k r z z' i) g ξ y (-1) 0 := comRule_zb z z' hD hg
  have hloc : ∀ p q : Fin 2, tL k r z z' i Y p q (fun x => star (zetaL k r z z' i x) • f x) g =
      tL k r z z' i Y p q (fun x => zbF k r z z' i x • f x) g := fun p q =>
    (ll_tL hD z z' Y p q).loc _ _ (fun x hx => by rw [zb_eq z z' hx.1]) g hg
  rw [hloc, hloc, hloc, zb_eq z z' hg.1]
  simp only [t01, t10, t11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ch_rule R1 ξ y u hf, capelli_two_swap_left η ξ y x]
    module
  · have h := capelli_two_commutation_rule R1 one_ne_zero (sm_zeta z z') ξ y u hf
    rw [capelli_two_swap_left η ξ y x, capelli_two_swap_left η ξ y x] at h
    exact h
  · rw [ch_rule R1 η x (u - 1) hf, capelli_two_same_left]
    module
  · rw [ch_rule R2 η x (u - 1) hf, sub_zero, capelli_two_swap_right η ξ y x]
    module
  · rw [ch_rule R2 ξ y u hf, capelli_two_same_left]
    module
  · have h := capelli_two_commutation_rule R2 (neg_ne_zero.2 one_ne_zero) (sm_zb z z') η x (u - 1) hf
    rw [sub_zero, capelli_two_swap_right η ξ y x, capelli_two_swap_right η ξ y x] at h
    exact h
end Formalism.FourierDecayAlt.P.Qx5
