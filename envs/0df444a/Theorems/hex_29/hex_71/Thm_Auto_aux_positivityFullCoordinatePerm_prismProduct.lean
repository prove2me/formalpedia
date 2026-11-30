-- Prove2me | Theorems.hex_29.hex_71.Thm_Auto_aux_positivityFullCoordinatePerm_prismProduct
-- name    : Auto.aux_positivityFullCoordinatePerm_prismProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:45.551851+00:00
-- url     : https://prove2.me/theorems/297191a1-e3a1-5a83-8bbf-3ef947d14f32
-- title:
--   Auto: aux positivity Full Coordinate Perm prism Product
-- statement:
--   Auxiliary reindexing of the full prism product under the positivity coordinate
--   permutation.  It is needed to turn the original function tuple into a
--   Schwartz tuple precomposed with the inverse ambient permutation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9604-L9623
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9604-L9623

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

theorem Auto.aux_positivityFullCoordinatePerm_prismProduct (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → RealVector n → ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) :
    (∏ h : Fin (k + 1) → Fin 2,
      ∏ j : Fin (n - (k + 1) + 1),
        F (prismIndex (by omega) hkn j)
          (aux_positivityFullCoordinatePerm n k hkn i
            (prismPoint (by omega) hkn y x h j))) =
      ∏ h : Fin (k + 1) → Fin 2,
        ∏ j : Fin (n - (k + 1) + 1),
          F (prismIndex (by omega) hkn j)
            (prismPoint (by omega) hkn
              (aux_positivityCoordinatePerm k i y.1,
                aux_positivityCoordinatePerm k i y.2) x h j) := by sorry
