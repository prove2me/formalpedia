-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismTailScalarTranslation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:14:58.333096+00:00
-- url     : https://prove2.me/submissions/33a67731-1df2-4cc6-9763-3a14e7d008c8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_c3.hex_bc.Thm_Auto_aux_measurePreserving_scalarTranslation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ)
    (a : RealVector k) :
    MeasurePreserving
      (fun p : ℝ × RealVector d =>
        (p.1 - coordinateSum a - coordinateSum p.2, p.2)) volume volume := by
  convert aux_measurePreserving_scalarTranslation d
    (fun t => -coordinateSum a - coordinateSum t)
    ((continuous_const.sub (aux_continuous_coordinateSum d)))
    using 1
  funext p
  rcases p with ⟨q, t⟩
  apply Prod.ext <;> ring
end Auto
