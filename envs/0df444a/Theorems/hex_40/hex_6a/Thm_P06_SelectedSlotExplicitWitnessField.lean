-- Prove2me | Theorems.hex_40.hex_6a.Thm_P06_SelectedSlotExplicitWitnessField
-- name    : P06_SelectedSlotExplicitWitnessField
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:26:10.459366+00:00
-- url     : https://prove2.me/theorems/406a2572-f68d-58ff-997b-32269f7d2904
-- title:
--   Explicit small finite-field counterwitness for a nonzero selected-slot residual
-- statement:
--   Let a selected-slot Boolean specialization of an F₂ polynomial be nonzero and have total degree D. In the binary Galois extension of degree 1+ceil(log₂(D+1)), the field size is 2 to that degree, strictly exceeds D, and is at most 4(D+1). There exists an assignment to the remaining variables where the mapped residual is nonzero, and there is no ordinary polynomial repair in the displayed selected Boolean slots over that extension. The field and witness are mathematical existence constructions; no field-construction algorithm, bit-time bound, or coNP classification is claimed.
-- source:
--   Explicit finite-field specialization of the public selected-slot base-change counterwitness.

import Definitions.hex_4c.hex_54.Def_P06_ExplicitWitnessFieldModel
open P06ExplicitWitnessField

theorem P06_SelectedSlotExplicitWitnessField {k m : Nat}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool) (hres : evalBooleanProof a p ≠ 0) :
    let D := (evalBooleanProof a p).totalDegree
    let K := WitnessField D
    let f := algebraMap (ZMod 2) K
    Nat.card K = 2 ^ extensionDegree D ∧ D < Nat.card K ∧
    Nat.card K ≤ 4 * (D + 1) ∧
    ∃ u : Fin m → K,
      MvPolynomial.eval u
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by sorry
