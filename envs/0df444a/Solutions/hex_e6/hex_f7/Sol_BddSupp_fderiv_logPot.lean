-- Prove2me | solution 1 for BddSupp.fderiv_logPot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:53.017132+00:00
-- url     : https://prove2.me/submissions/c975785d-82d2-4007-aabf-201f277fae49

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a3.hex_d9.Thm_BddSupp_hasFDerivAt_logPot

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) : fderiv ℝ (logPot f) = gradPot f :=
  funext fun w => (hf.hasFDerivAt_logPot w).fderiv
end BddSupp
