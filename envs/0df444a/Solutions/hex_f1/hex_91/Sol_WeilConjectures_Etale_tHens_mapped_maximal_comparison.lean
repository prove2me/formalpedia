-- Prove2me | solution 1 for WeilConjectures.Etale.tHens_mapped_maximal_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:07.863247+00:00
-- url     : https://prove2.me/submissions/fb2f59bd-d331-40d4-b896-61d9a4a15b69

import Mathlib
import Theorems.hex_dc.hex_14.Thm_WeilConjectures_Etale_maximalIdeal_le_radical_map
import Theorems.hex_cb.hex_71.Thm_WeilConjectures_Etale_pairHenselization_equiv_of_le_radical
import Theorems.hex_4a.hex_89.Thm_WeilConjectures_Etale_tIdeal_le_radical

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHens_mapped_maximal_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Henselizing $C[t]$ along $\mathfrak m_AC$ or $\mathfrak m_C$ gives the same ring -/
theorem _root_.solution
    (A C : Type) [ringA : CommRing A] [henselA : HenselianLocalRing A]
    [ringC : CommRing C] [localC : IsLocalRing C] [algAC : Algebra A C]
    [finiteC : Module.Finite A C] :
    Nonempty (THens C ((maximalIdeal A).map (algebraMap A C)) ≃+*
      THens C (maximalIdeal C)) := by
  have : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  have hcomap : (maximalIdeal C).comap (algebraMap A C) = maximalIdeal A :=
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (maximalIdeal C)
    IsLocalRing.eq_maximalIdeal this
  have hmC : (maximalIdeal A).map (algebraMap A C) ≤ maximalIdeal C :=
    Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have h₁₂ : tIdeal C ((maximalIdeal A).map (algebraMap A C)) ≤ tIdeal C (maximalIdeal C) :=
    sup_le_sup_right (Ideal.map_mono hmC) _
  have h₂₁ : tIdeal C (maximalIdeal C) ≤
      (tIdeal C ((maximalIdeal A).map (algebraMap A C))).radical :=
    tIdeal_le_radical C _ _ (maximalIdeal_le_radical_map A C)
  obtain ⟨e⟩ := pairHenselization_equiv_of_le_radical _ _ h₁₂ h₂₁
  exact ⟨e⟩

end WeilConjectures.Etale
end

end
