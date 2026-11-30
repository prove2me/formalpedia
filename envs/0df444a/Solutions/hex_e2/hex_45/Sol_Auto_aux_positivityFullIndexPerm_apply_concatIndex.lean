-- Prove2me | solution 1 for Auto.aux_positivityFullIndexPerm_apply_concatIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:54.467357+00:00
-- url     : https://prove2.me/submissions/8a9149c4-64a8-4dc2-8214-4d83dc5d8846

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
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (s : Fin (k + 1) ⊕ Fin (n - (k + 1))) :
    aux_positivityFullIndexPerm n k hkn i (aux_concatIndexEquiv n (k + 1) hkn s) =
      aux_concatIndexEquiv n (k + 1) hkn
        ((Equiv.sumCongr (aux_positivityIndexPerm k i)
          (Equiv.refl (Fin (n - (k + 1)))) ) s) := by
  simp [aux_positivityFullIndexPerm]
end Auto
