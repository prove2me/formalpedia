-- Prove2me | solution 2 for Menger.Aux.path_R
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T21:49:18.780911+00:00
-- url     : https://prove2.me/submissions/bcd2b3c0-d553-4e91-a91a-82d789022912

module
public import Mathlib
public import Definitions.hex_4a.hex_a9.Def_MengerHamilton_MengerCore
public import Theorems.hex_ab.hex_30.Thm_Menger_Aux_path_takeUntil_end_not_mem

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open Menger Menger.Aux
variable {V : Type*}
namespace Menger.Aux
theorem _root_.solution {H : SimpleGraph V} {A X Y : Finset V} (hYX : Y ⊆ X) {a v : V} (ha : a ∈ A)
    (p : H.Walk a v) (hp : p.IsPath) (hX : ∀ w ∈ p.support, w ∈ X → w = v) {w : V}
    (hw : w ∈ p.support) (hne : w ≠ v) : R H A Y w := by
  classical
  refine ⟨a, ha, p.takeUntil w hw, fun u hu huY => ?_⟩
  have hu' := p.support_takeUntil_subset_support hw hu
  have := hX u hu' (hYX huY)
  subst this
  exact path_takeUntil_end_not_mem p hp hw hne hu
end Menger.Aux
