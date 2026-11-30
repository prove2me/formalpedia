-- Prove2me | solution 1 for Auto.aux_augmentedIncreaseParameters_scales_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:14.031137+00:00
-- url     : https://prove2.me/submissions/35c0a5da-579d-4ce8-8fe6-910de07456e1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1} (i : Fin γ.k)
    (ι : MultiplierIndex γ) {C : ℝ} (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (q : Fin γ.k) :
    (aux_augmentedIncreaseParameters γ i ι w b hb m).scales q.castSucc =
      if q < i then γ.scales q else if q = i then w.scales b m
      else fun s r => γ.scales q s (r - 1) := by
  simp [aux_augmentedIncreaseParameters, aux_augmentedIncreaseScales]
end Auto
