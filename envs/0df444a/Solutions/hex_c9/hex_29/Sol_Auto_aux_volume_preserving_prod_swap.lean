-- Prove2me | solution 1 for Auto.aux_volume_preserving_prod_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:35:41.544993+00:00
-- url     : https://prove2.me/submissions/68c9ad21-e119-4045-9252-015fe746d6f6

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
theorem _root_.solution {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (Prod.swap : E × F → F × E) (μ.prod ν) (ν.prod μ) :=
  Measure.measurePreserving_swap
end Auto
