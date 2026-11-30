-- Prove2me | solution 1 for Auto.aux_singlyCancellative_scalarTranslationIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:37:59.90189+00:00
-- url     : https://prove2.me/submissions/cfb0386e-0cda-406c-a109-5b184f8a30a5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (f : ℝ → ℝ) :
    (∫ q : ℝ, f (c + q)) = ∫ q : ℝ, f q := by
  have hmp : MeasurePreserving (MeasurableEquiv.addLeft c : ℝ ≃ᵐ ℝ) volume volume := by
    simpa using (measurePreserving_add_left (volume : Measure ℝ) c)
  simpa using hmp.integral_comp' f
end Auto
