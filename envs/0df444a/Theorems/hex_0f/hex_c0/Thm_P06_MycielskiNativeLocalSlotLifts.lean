-- Prove2me | Theorems.hex_0f.hex_c0.Thm_P06_MycielskiNativeLocalSlotLifts
-- name    : P06_MycielskiNativeLocalSlotLifts
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:54:19.584165+00:00
-- url     : https://prove2.me/theorems/0fc04460-69ca-51a3-8b73-4e712ece236c
-- title:
--   Mycielski native local edge and coverage slot lifts
-- statement:
--   Over the ordinary polynomial ring P = F₂[X₀,…,X₁₀], the local recoloring edge expression has a linear lift using only four original Mycielski edge slots: base-base xx′, shadow-base yx′, base-shadow xy′, and deleted-color base-base ss′. Its native-slot substitution equals the recolored edge conflict polynomial, and all-zero source slots give zero. For every finite list ys, a guarded one-row coverage lift using base coverage, shadow coverage, and the apex-shadow edge slot specializes to the target product coverage polynomial; setting those source slots to zero gives zero. Neither statement assumes Boolean slot values or idempotence. This package does not prove an apex-global recursive certificate, a degree bound for that recursion, or a DAG/size bound.
-- source:
--   P06 Mycielski local native-slot bridge; no global recursion or complexity claim.

import Definitions.hex_92.hex_96.Def_P06_MycielskiNativeLocalSlotLiftModel
open P06MycielskiNativeLocalSlotLifts

theorem P06_MycielskiNativeLocalSlotLifts :
    (∀ x s y x' s' y' : P,
      edgeSlotLift 0 0 0 0 x s y x' s' y' = 0 ∧
      edgeSlotLift (x * x') (y * x') (x * y') (s * s') x s y x' s' y' =
        nativeEdge x s y x' s' y') ∧
    (∀ guard w s F : P, ∀ ys : List P, ∀ t : P,
      coverageRowLift guard w s F (coverageFactorsK s ys)
        (coverageFactorsJ ys) ((1 + s) * F)
        ((1 + t) * coverageFactorsJ ys) (w * t) =
          (guard * w) * F * coverageFactorsH s ys ∧
      coverageRowLift guard w s F (coverageFactorsK s ys)
        (coverageFactorsJ ys) 0 0 0 = 0) := by sorry
