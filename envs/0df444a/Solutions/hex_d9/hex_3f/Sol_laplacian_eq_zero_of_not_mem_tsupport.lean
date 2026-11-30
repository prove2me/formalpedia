-- Prove2me | solution 1 for laplacian_eq_zero_of_not_mem_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:22.066136+00:00
-- url     : https://prove2.me/submissions/81951235-e4c4-407c-b436-f57f6509d3ee

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}
theorem _root_.solution {z : ℂ} (hz : z ∉ tsupport ψ) :
    Laplacian.laplacian ψ z = 0 := by
  have h : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, laplacian_eq_fderiv_fderiv_real]
  simp
