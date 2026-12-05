-- Prove2me | solution 1 for WeilConjectures.Etale.maximalIdeal_le_radical_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:11.876736+00:00
-- url     : https://prove2.me/submissions/20c70e84-addc-4a58-8056-55e841e01cee

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.maximalIdeal_le_radical_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- $\mathfrak m_C\subseteq\sqrt{\mathfrak m_AC}$ for $C$ finite local -/
theorem _root_.solution
    (A C : Type) [CommRing A] [IsLocalRing A] [CommRing C] [IsLocalRing C] [Algebra A C]
    [Module.Finite A C] :
    maximalIdeal C ≤ ((maximalIdeal A).map (algebraMap A C)).radical := by
  have : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun J hJ ↦ ?_
  obtain ⟨hJm, hJp⟩ := hJ
  have : J.IsPrime := hJp
  have hle : maximalIdeal A ≤ J.comap (algebraMap A C) := Ideal.map_le_iff_le_comap.mp hJm
  have hcomap : J.comap (algebraMap A C) = maximalIdeal A :=
    ((maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  have : J.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) J
    (by rw [hcomap]; exact maximalIdeal.isMaximal A)
  exact (IsLocalRing.eq_maximalIdeal this).ge

end WeilConjectures.Etale
end

end
