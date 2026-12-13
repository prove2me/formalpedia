-- Prove2me | solution 1 for RSSD.RLN.V_da
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:10.568525+00:00
-- url     : https://prove2.me/submissions/18ff6457-af79-40c4-9f4e-942bcb2e2389
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core
import Theorems.hex_91.hex_c9.Thm_RSSD_RLN_V_cd

namespace RSSD
































section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN







lemma V_da (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)
    (x : R2) (hx : hi < x 1) : DifferentiableAt ℝ (V k c0 f c) x := by
  have hv := V_cd k hk f hf lo hi c0 ((hi + x 1) / 2) (x 1 + 1) hlo hhi hc0 (by linarith) c hc Mc hMc
  have hU : IsOpen {y : R2 | (hi + x 1) / 2 < y 1 ∧ y 1 < x 1 + 1} :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 => y 1)).inter
      (isOpen_lt (by fun_prop : Continuous fun y : R2 => y 1) continuous_const)
  exact (hv.contDiffAt (hU.mem_nhds ⟨by linarith, by linarith⟩)).differentiableAt (by norm_num)


end RLN

end











end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.V_da := @RSSD.RLN.V_da
