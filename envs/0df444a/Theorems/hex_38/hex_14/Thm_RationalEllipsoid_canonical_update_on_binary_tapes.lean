-- Prove2me | Theorems.hex_38.hex_14.Thm_RationalEllipsoid_canonical_update_on_binary_tapes
-- name    : RationalEllipsoid.canonical_update_on_binary_tapes
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:35:19.864273+00:00
-- url     : https://prove2.me/theorems/38143008-9057-5ef3-9f07-a3d5c1a754fe
-- title:
--   Canonical rational ellipsoid updates on ordinary Boolean Turing tapes
-- statement:
--   One ordinary Boolean stack Turing machine takes unary dimension and iteration counters followed by a binary rational shape matrix, cut direction, and center. It outputs the exact prescribed rounded matrix and center in canonical self-delimiting binary rational fields in a polynomial number of steps in the full input length, for every positive cut quadratic form and every dimension at least two.
-- source:
--   Rounded ellipsoid bit implementation for HMBinPacking Lemma 6, using RationalEllipsoid.canonical_update_realizer and the public raw-stack parser/serializer.

import Mathlib
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

open Matrix EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision
open EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

namespace RationalEllipsoid

theorem canonical_update_on_binary_tapes :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ (n k : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ),
      0 < a ⬝ᵥ (A *ᵥ a) →
      let unary := fun i : ℕ => List.replicate i true ++ [false]
      let mat := fun B : Matrix (Fin n) (Fin n) ℚ => (List.ofFn (fun i => HMBinPacking.encVec (B i))).flatten
      let input := unary n ++ unary k ++ mat A ++ HMBinPacking.encVec a ++ HMBinPacking.encVec c
      let g := gridDenominator (2*k+2) (2*n+4) n
      HMBinPacking.OutputsWithin M input
        (mat (roundedStepShape n A a g (stepAccuracy n)) ++ HMBinPacking.encVec (roundedCenter n A a c g))
        (p.eval input.length) := by sorry

end RationalEllipsoid
