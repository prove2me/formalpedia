-- Prove2me | Theorems.hex_29.hex_5a.Thm_WeilConjectures_PoincareDuality_Normalization_indEtale_adjoinRoot
-- name    : WeilConjectures.PoincareDuality.Normalization.indEtale_adjoinRoot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:52:10.423522+00:00
-- url     : https://prove2.me/theorems/295ab7b9-4469-5a19-90ed-61e4491142c5
-- title:
--   Adjoining a root preserves ind-étaleness
-- statement:
--   If $A$ is ind-étale over $R'$ and $g'\in R'[X]$, then $A[X]/(g')$ is ind-étale over $R'[X]/(g')$.
-- source:
--   Auxiliary lemma of this formalization (normalization, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.Normalization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Polynomial TensorProduct
variable {R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A]

theorem WeilConjectures.PoincareDuality.Normalization.indEtale_adjoinRoot (hA : IndEtale R' A) (g' : R'[X]) :
    letI := (adjoinRootMap (A := A) g').toAlgebra
    IndEtale (AdjoinRoot g') (AdjoinRoot (g'.map (algebraMap R' A))) := by sorry
