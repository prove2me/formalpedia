-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSet_env
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:43:16.289549+00:00
-- url     : https://prove2.me/submissions/b4cfcb78-c29d-473e-a469-207e8624504e

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_89.hex_7e.Thm_Formalism_MainNotions_G_Joints_Stab_sup
import Theorems.hex_24.hex_49.Thm_Formalism_MainNotions_G_Joints_isoSet_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (hE : IsGLRep E) (Om : Set (Fin n → ℤ)) (x : V) (hx : x ∈ Submodule.span K (isoSet E Om ⊤)) :
    ∃ P : Submodule K V, FiniteDimensional K P ∧ Stab E P ∧ x ∈ Submodule.span K (isoSet E Om P) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨nu, hnu, v, -, hv, u, hu, rfl⟩ := hy
    obtain ⟨P, hfd, hvP, hst⟩ := hE.2.1 v
    exact ⟨P, hfd, hst, Submodule.subset_span ⟨nu, hnu, v, hvP, hv, u, hu, rfl⟩⟩
  | zero =>
    exact ⟨⊥, inferInstance, fun a b x hx => by
      rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨P1, f1, s1, m1⟩ := hy
    obtain ⟨P2, f2, s2, m2⟩ := hz
    have := f1
    have := f2
    exact ⟨P1 ⊔ P2, inferInstance, Stab_sup E _ _ s1 s2,
      Submodule.add_mem _ (Submodule.span_mono (isoSet_mono E Om le_sup_left) m1)
        (Submodule.span_mono (isoSet_mono E Om le_sup_right) m2)⟩
  | smul c y _ hy =>
    obtain ⟨P, f, s, m⟩ := hy
    exact ⟨P, f, s, Submodule.smul_mem _ _ m⟩
end Formalism.MainNotions.G.Joints
