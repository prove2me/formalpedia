-- Prove2me | solution 1 for PI.EntAtD.W.lap_tm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:11.297464+00:00
-- url     : https://prove2.me/submissions/04f3a44f-6f87-4c3a-be50-12fc5031e189

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
import Theorems.hex_79.hex_6f.Thm_PI_EntAtD_W_pw_prod
import Theorems.hex_24.hex_9d.Thm_PI_EntAtD_W_lap_mul
import Theorems.hex_bd.hex_53.Thm_PI_EntAtD_W_relL_lt
import Theorems.hex_b8.hex_0c.Thm_PI_EntAtD_W_gf_mem
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}
namespace PI.EntAtD.W
theorem _root_.solution (t : H) (n : ℕ) :
    ∀ (L : List (ℕ × Fin N1)) (h : PolyXZ H N0 N1) (k : ℕ),
      (∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) →
      SDegD (fun b : Fin N1 => dRow (N0 := N0) t 0 b) k h →
      nzc L + min (z0c L) k < n → (lapT N0 N1 t ^ n) (tmL t L h) = 0 := by
  induction n with
  | zero => intro L h k _ _ hb; omega
  | succ n ih =>
    intro L h k hh hk hb
    rw [pow_succ, Module.End.mul_apply]
    have e : lapT N0 N1 t (tmL t L h) = Gf t (L.map (lfo (N0 := N0) t)).prod h :=
      lap_mul t _ h (pw_prod t L) hh
    rw [e]
    have key : ∀ x ∈ Submodule.span ℤ (GS (N0 := N0) t L k), (lapT N0 N1 t ^ n) x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨L', h', k', rfl, h1, h2, h3⟩ := hx
        exact ih L' h' k' h1 h2 (by have := relL_lt h3; omega)
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    exact key _ (gf_mem t L h k hh hk)
end PI.EntAtD.W
