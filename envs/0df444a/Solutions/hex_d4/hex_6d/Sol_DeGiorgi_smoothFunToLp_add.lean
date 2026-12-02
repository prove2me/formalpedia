-- Prove2me | solution 1 for DeGiorgi.smoothFunToLp_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:55:24.372435+00:00
-- url     : https://prove2.me/submissions/4d3f5e38-d7de-466f-801c-816ec75b0436

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothFunToLp hΩ (hu.add hv) = smoothFunToLp hΩ hu + smoothFunToLp hΩ hv := by
  let _ := (inferInstance : NeZero d)
  let huLp := (smoothTestWitness hΩ hu).memLp
  let hvLp := (smoothTestWitness hΩ hv).memLp
  let huvLp := (smoothTestWitness hΩ (hu.add hv)).memLp
  change huvLp.toLp (fun x => u x + v x) = huLp.toLp u + hvLp.toLp v
  exact (MemLp.toLp_add huLp hvLp).symm
end DeGiorgi
