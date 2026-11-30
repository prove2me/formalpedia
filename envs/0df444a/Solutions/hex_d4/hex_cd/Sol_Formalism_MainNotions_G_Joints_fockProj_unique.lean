-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.fockProj_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:25.527192+00:00
-- url     : https://prove2.me/submissions/10e898d8-06fd-437e-8425-f7d20b169446

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_83.hex_8f.Thm_Formalism_MainNotions_G_Joints_fock_nondeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {K : Type*} [Field K] [CharZero K] {ι : Type*} {r : ℕ} (d : ι → ℕ)
    (U : Set (MvPolynomial (ι × Fin r) K)) (π π' : MvPolynomial (ι × Fin r) K →ₗ[K] MvPolynomial (ι × Fin r) K)
    (h : Formalism.MainNotions.PlaneGramData.IsFockProj d U π) (h' : Formalism.MainNotions.PlaneGramData.IsFockProj d U π') :
    ∀ F ∈ Pol K r d, π F = π' F := by
  intro F hF
  refine fock_nondeg d _ _ (h.1 F hF).1 (h'.1 F hF).1 fun G hG => ?_
  calc fock (π F) G = fock (π' (π F)) G := by rw [h'.2.1 _ (h.1 F hF).1 (h.1 F hF).2]
    _ = fock (π F) (π' G) := h'.2.2 _ (h.1 F hF).1 _ hG
    _ = fock F (π (π' G)) := h.2.2 _ hF _ (h'.1 G hG).1
    _ = fock F (π' G) := by rw [h.2.1 _ (h'.1 G hG).1 (h'.1 G hG).2]
    _ = fock (π' F) G := (h'.2.2 _ hF _ hG).symm
end Formalism.MainNotions.G.Joints
