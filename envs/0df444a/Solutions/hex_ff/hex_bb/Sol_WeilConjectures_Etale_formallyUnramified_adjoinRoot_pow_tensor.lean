-- Prove2me | solution 1 for WeilConjectures.Etale.formallyUnramified_adjoinRoot_pow_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:12.97569+00:00
-- url     : https://prove2.me/submissions/d7d464cb-3753-447b-98fc-84a2a79137be

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs
import Theorems.hex_bf.hex_99.Thm_WeilConjectures_Etale_formallyUnramified_baseChange_adjoinRoot_uniformizer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formallyUnramified_adjoinRoot_pow_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- $S$ is formally unramified over $O_1$ -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (d : ℕ) :
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    let _ := (adjoinRootPowMap π e d).toAlgebra
    Algebra.FormallyUnramified (AdjoinRoot (X ^ (e * d) - C π))
      (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
        AdjoinRoot (X ^ e - C (w : B))) := by
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  let _ := (adjoinRootPowMap π e d).toAlgebra
  exact (formallyUnramified_baseChange_adjoinRoot_uniformizer π πB hπB e he w hw hsepAB
    (AdjoinRoot (X ^ (e * d) - C π))).2

end WeilConjectures.Etale

end
