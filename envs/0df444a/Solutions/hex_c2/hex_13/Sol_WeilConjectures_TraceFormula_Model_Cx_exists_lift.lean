-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:25.692916+00:00
-- url     : https://prove2.me/submissions/d3ebc55d-08cd-4289-8098-83dcf4ba125c

import Mathlib
import Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_53.hex_df.Thm_WeilConjectures_TraceFormula_Model_Cx_liftInv_step

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.exists_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

namespace Cx

universe u v v' v''

variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}

variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

/-- Chain maps from a bounded complex of projectives lift through a quasi-isomorphism up to homotopy -/
theorem _root_.solution (hP : ∀ i, N < i → Subsingleton (P.X i)) (hu : IsChain D L u)
    (hq : IsQIso D L u) {w : ∀ i, P.X i →ₗ[R] L.X i} (hw : IsChain P L w) :
    ∃ w' : ∀ i, P.X i →ₗ[R] D.X i, IsChain P D w' ∧ Htp P L (fun i ↦ (u i).comp (w' i)) w := by
  have key : ∀ m, m ≤ N + 1 → ∃ w' s, LiftInv u w (N + 1 - m) w' s := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨_, _, liftInv_top hP w⟩
    | succ m ih =>
      intro hm
      obtain ⟨w', s, hI⟩ := ih (by omega)
      have : N + 1 - m = N - m + 1 := by omega
      rw [this] at hI
      obtain ⟨w'', s', hI'⟩ := liftInv_step hu hq hw (N - m) hI
      exact ⟨w'', s', by rwa [show N + 1 - (m + 1) = N - m by omega]⟩
  obtain ⟨w', s, hA, hB, h0⟩ := key (N + 1) le_rfl
  rw [Nat.sub_self] at hA hB h0
  refine ⟨w', fun i x ↦ (hA i (Nat.zero_le _) x).symm, s, fun i x ↦ ?_⟩
  cases i with
  | zero => rw [h0 rfl x]; rfl
  | succ i =>
    rw [hB i (Nat.zero_le _) x, hc_succ_apply, add_assoc]
    rfl

end Cx

end WeilConjectures.TraceFormula.Model
end

end
