-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.jet_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:05.887022+00:00
-- url     : https://prove2.me/submissions/141c5dfc-b473-4cd1-b652-cc73c9732bfc

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_21.hex_f4.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_wd
import Theorems.hex_64.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_smooth_comp
import Theorems.hex_35.hex_38.Thm_Formalism_FourierDecayAlt_P_NFx4_ev_MF
import Theorems.hex_14.hex_53.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_adjoin
import Theorems.hex_b8.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_qminor_mem
import Theorems.hex_a4.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx2_good_qminor
import Theorems.hex_b3.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx5_rep_qminor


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
theorem _root_.solution (hD : IsOpen D) (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U)
    {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) {t : ℕ}
    (a b : Fin t → Fin (mdim k r i)) (u : ℂ) :
    JetT U (zetaL k r z z' i g)
      (fun f => qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u (fun y => f (zetaL k r z z' i y) • h y) g) := by
  obtain ⟨ι, _, w, Tw, hE⟩ := exp_adjoin z z' hD hU hDU (qminor_mem (E := E) hD a b u)
  let v : VS k r i D E := ⟨cut k r i D h, cut_mem hD hh⟩
  refine ⟨ι, inferInstance, w, fun j => (Tw j v : Mx k r → E) g, fun f hf => ?_⟩
  have hf0 := smooth_comp z z' hD hDU hf
  have e1 : qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u (fun y => f (zetaL k r z z' i y) • h y) g =
      (qminor (Eh (E := E) hD) a b u (MF z z' hD f v) : Mx k r → E) g := by
    rw [rep_qminor hD a b u _ g hg]
    refine (good_qminor hD a b u).loc _ _ (fun x hx => ?_) g hg
    rw [ev_MF z z' hD hf0 v hx]
    show f (zetaL k r z z' i x) • h x = f (zetaL k r z z' i x) • cut k r i D h x
    rw [cut_of_mem h hx]
  show qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u (fun y => f (zetaL k r z z' i y) • h y) g = _
  rw [e1, ← Module.End.mul_apply, hE f hf]
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ev_MF z z' hD (smooth_comp z z' hD hDU (contDiffOn_wd hU hf (w j))) _ hg]
end Formalism.FourierDecayAlt.P.NFx4
