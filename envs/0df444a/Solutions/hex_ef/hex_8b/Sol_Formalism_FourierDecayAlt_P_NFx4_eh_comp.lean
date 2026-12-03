-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.eh_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:31.917908+00:00
-- url     : https://prove2.me/submissions/3af1621f-2646-4e5a-8409-aefe3d022f26

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_e9.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_fderiv_wirt
import Theorems.hex_93.hex_e3.Thm_Formalism_FourierDecayAlt_P_NFx4_rd_comp
import Theorems.hex_6d.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_rd_star
import Theorems.hex_5f.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx2_good_eh
import Theorems.hex_07.hex_39.Thm_Formalism_FourierDecayAlt_P_Qx2_hpart_lev
import Theorems.hex_40.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx5_zb_eq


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
    (hf : ContDiffOn ℝ ∞ f U) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) (a b : Fin (mdim k r i)) :
    EH k r (posL k r i a) (posL k r i b) (fun y => f (zetaL k r z z' i y)) g =
      dZ f (zetaL k r z z' i g) * EH k r (posL k r i a) (posL k r i b) (zetaL k r z z' i) g +
        dZb f (zetaL k r z z' i g) * EH k r (posL k r i a) (posL k r i b) (zbF k r z z' i) g := by
  have hz : EH k r (posL k r i a) (posL k r i b) (zbF k r z z' i) g =
      EH k r (posL k r i a) (posL k r i b) (fun y => star (zetaL k r z z' i y)) g :=
    (good_eh (E := ℂ) hD a b).loc _ _ (fun x hx => (zb_eq z z' hx.1).symm) g hg
  rw [hz]
  show RdV _ _ g + Complex.I • RdV _ _ g =
    dZ f (zetaL k r z z' i g) * (RdV _ _ g + Complex.I • RdV _ _ g) +
      dZb f (zetaL k r z z' i g) * (RdV _ _ g + Complex.I • RdV _ _ g)
  rw [rd_comp z z' hU hDU hf hg (hpart_lev i a b).1, rd_comp z z' hU hDU hf hg (hpart_lev i a b).2,
    rd_star z z' hg (hpart_lev i a b).1, rd_star z z' hg (hpart_lev i a b).2, fderiv_wirt, fderiv_wirt]
  simp only [smul_eq_mul]
  ring
end Formalism.FourierDecayAlt.P.NFx4
