-- Prove2me | solution 1 for ClassNumberFormula.quadSqrtD_conj
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:13.341905+00:00
-- url     : https://prove2.me/submissions/3fd228bb-6136-419a-8aa1-0ab64823f9cd

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) (hσ : σ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :
    σ (quadSqrtD m) = -quadSqrtD m := by
  unfold quadSqrtD
  split_ifs
  · exact hσ
  · rw [map_mul, hσ, map_ofNat]; ring
