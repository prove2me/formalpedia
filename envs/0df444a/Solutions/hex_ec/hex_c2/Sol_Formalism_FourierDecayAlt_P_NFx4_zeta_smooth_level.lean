-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.zeta_smooth_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:34.347439+00:00
-- url     : https://prove2.me/submissions/f39f5d0a-c328-4baa-9b49-f4b0f444f9d6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_f3.hex_92.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_zero
import Theorems.hex_00.hex_fe.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_add
import Theorems.hex_14.hex_52.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_sub
import Theorems.hex_71.hex_63.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_val
import Theorems.hex_f0.hex_5d.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_dZ
import Theorems.hex_5a.hex_1c.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_dZb
import Theorems.hex_84.hex_a2.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_tL
import Theorems.hex_4d.hex_19.Thm_Formalism_FourierDecayAlt_P_NFx4_diagonal_monomial_action
import Theorems.hex_69.hex_b4.Thm_Formalism_FourierDecayAlt_P_NFx4_lower_left_monomial_action
import Theorems.hex_6d.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_upper_right_monomial_action
import Theorems.hex_9d.hex_76.Thm_Formalism_FourierDecayAlt_P_NFx4_mono_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (Y : ℂ) :
    tL k r z z' i Y 1 0 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 1 0 h g - dZ f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g ∧
    tL k r z z' i Y 1 1 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g ∧
    tL k r z z' i Y 0 1 (fun y => f (zetaL k r z z' i y) • h y) g =
        f (zetaL k r z z' i g) • tL k r z z' i Y 0 1 h g + dZb f (zetaL k r z z' i g) • tL k r z z' i Y 1 1 h g := by
  set ζ0 := zetaL k r z z' i g with hζ0
  have h0 : ζ0 ∈ U := hDU g hg.2
  have J := fun p q => jet_tL z z' hD hU hDU hh hg Y p q
  refine ⟨?_, ?_, ?_⟩
  · have hJ := jet_sub (J 1 0) (jet_sub (jet_val (U := U) (ζ0 := ζ0) (tL k r z z' i Y 1 0 h g))
      (jet_dZ (U := U) (ζ0 := ζ0) (tL k r z z' i Y 1 1 h g)))
    have := jet_zero hU h0 hJ (fun j l => by
      beta_reduce
      rw [lower_left_monomial_action z z' hD hh hg Y j l, (mono_at ζ0 j l).1, (mono_at ζ0 j l).2.1]
      split_ifs <;> simp_all) f hf
    exact sub_eq_zero.mp this
  · have hJ := jet_sub (J 1 1) (jet_val (U := U) (ζ0 := ζ0) (tL k r z z' i Y 1 1 h g))
    have := jet_zero hU h0 hJ (fun j l => by
      beta_reduce
      rw [diagonal_monomial_action z z' hD hh hg Y j l, (mono_at ζ0 j l).1]
      split_ifs <;> simp_all) f hf
    exact sub_eq_zero.mp this
  · have hJ := jet_sub (J 0 1) (jet_add (jet_val (U := U) (ζ0 := ζ0) (tL k r z z' i Y 0 1 h g))
      (jet_dZb (U := U) (ζ0 := ζ0) (tL k r z z' i Y 1 1 h g)))
    have := jet_zero hU h0 hJ (fun j l => by
      beta_reduce
      rw [upper_right_monomial_action z z' hD hh hg Y j l, (mono_at ζ0 j l).1, (mono_at ζ0 j l).2.2]
      split_ifs <;> simp_all) f hf
    exact sub_eq_zero.mp this
end Formalism.FourierDecayAlt.P.NFx4
