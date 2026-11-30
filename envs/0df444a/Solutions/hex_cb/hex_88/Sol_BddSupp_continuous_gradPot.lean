-- Prove2me | solution 1 for BddSupp.continuous_gradPot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:56.338541+00:00
-- url     : https://prove2.me/submissions/690c6d1d-e93c-4fb1-b7f5-aed3e8266e86

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_f7.hex_5f.Thm_BddSupp_tendstoLocallyUniformly_gradPotReg
public import Theorems.hex_69.hex_91.Thm_BddSupp_continuous_gradPotReg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) : Continuous (gradPot f) :=
  hf.tendstoLocallyUniformly_gradPotReg.continuous
    (Eventually.of_forall fun (n : ℕ) =>
      hf.continuous_gradPotReg (ε := 1 / (n + 1 : ℝ)) (by positivity)).frequently
end BddSupp
