-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_of_isUnramifiedAt_of_map_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:10.996597+00:00
-- url     : https://prove2.me/submissions/8b83ca6b-0496-4bef-9644-08d717ef812a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_of_isUnramifiedAt_of_map_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing Polynomial

namespace WeilConjectures.Etale

/-- Unramifiedness over a subring through a factorization of maximal ideals -/
theorem _root_.solution
    {A₁ B B' : Type*} [CommRing A₁] [CommRing B] [CommRing B'] [Algebra A₁ B'] [Algebra B B']
    [Algebra.EssFiniteType A₁ B'] [Algebra.EssFiniteType B B']
    (P : Ideal A₁) [P.IsPrime] (mB : Ideal B) [mB.IsPrime] (Q : Ideal B') [Q.IsPrime]
    [Q.LiesOver P] [Q.LiesOver mB] [Algebra.IsUnramifiedAt B Q]
    (hgen : mB.map (algebraMap B (Localization.AtPrime Q)) ≤
      P.map (algebraMap A₁ (Localization.AtPrime Q))) :
    letI := Localization.AtPrime.algebraOfLiesOver P Q
    Algebra.IsSeparable P.ResidueField Q.ResidueField → Algebra.IsUnramifiedAt A₁ Q := by
  let _ := Localization.AtPrime.algebraOfLiesOver P Q
  intro hsep
  rw [Algebra.isUnramifiedAt_iff_map_eq A₁ P Q]
  refine ⟨hsep, le_antisymm ?_ ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A₁ B' (Localization.AtPrime Q)]
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q]
    have : p ∈ Q.under A₁ := by rwa [← Ideal.LiesOver.over (P := Q) (p := P)]
    exact this
  · let _ := Localization.AtPrime.algebraOfLiesOver mB Q
    have h := ((Algebra.isUnramifiedAt_iff_map_eq B mB Q).1 inferInstance).2
    rw [← h]
    exact hgen

end WeilConjectures.Etale

end
