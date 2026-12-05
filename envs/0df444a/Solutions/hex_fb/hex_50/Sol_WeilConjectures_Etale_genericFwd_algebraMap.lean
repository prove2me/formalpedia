-- Prove2me | solution 1 for WeilConjectures.Etale.genericFwd_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:19.517867+00:00
-- url     : https://prove2.me/submissions/300c02c6-daa4-43b0-9c56-8349ff2d3c93

import Mathlib
import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericFwd_algebraMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

/-- `genericFwd` on $R_1$ -/
theorem _root_.solution (r : R₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericFwd π πB e d w hw (algebraMap R₁ _ r) =
      algebraMap (O₁ ⊗[A₁] B') _ (tensorToBaseChange π πB e d w hw r) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  exact IsLocalization.map_eq _ _

end WeilConjectures.Etale

end
