-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_fixed_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:13:01.469336+00:00
-- url     : https://prove2.me/submissions/e9928c94-b254-4664-a891-a05f79bf8191

import Mathlib
import Definitions.hex_73.hex_04.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_fixed_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

/-- A p-group acting on a nonzero ℓ-torsion module has a nonzero fixed vector -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hP : IsPGroup ℓ Gal(M/E))
    (N : SmallEtaleAbelianSheaf (SpecK E)) [Finite (ToType (N.obj.obj (op (etaleObj E M))))]
    (hS : Nontrivial (ToType (N.obj.obj (op (etaleObj E M)))))
    (hℓ : ∀ s : ToType (N.obj.obj (op (etaleObj E M))), ℓ • s = 0) :
    ∃ v : ToType (N.obj.obj (op (etaleObj E M))), v ≠ 0 ∧
      ∀ σ : Gal(M/E), N.obj.map (autHom E E M σ).op v = v := by
  letI := galAct E M N
  have hsmul : ∀ (σ : Gal(M/E)) (s : ToType (N.obj.obj (op (etaleObj E M)))),
      σ • s = N.obj.map (autHom E E M σ).op s := fun _ _ ↦ rfl
  have hcard := hP.card_modEq_card_fixedPoints (ToType (N.obj.obj (op (etaleObj E M))))
  obtain ⟨x, hx⟩ := exists_ne (0 : ToType (N.obj.obj (op (etaleObj E M))))
  have hord : addOrderOf x = ℓ := addOrderOf_eq_prime (hℓ x) hx
  have hdvd : ℓ ∣ Nat.card (ToType (N.obj.obj (op (etaleObj E M)))) :=
    hord ▸ addOrderOf_dvd_natCard x
  have hdvd' : ℓ ∣ Nat.card (MulAction.fixedPoints Gal(M/E)
      (ToType (N.obj.obj (op (etaleObj E M))))) :=
    Nat.modEq_zero_iff_dvd.1 (hcard.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd))
  have h0 : (0 : ToType (N.obj.obj (op (etaleObj E M)))) ∈
      MulAction.fixedPoints Gal(M/E) (ToType (N.obj.obj (op (etaleObj E M)))) := fun σ ↦ by
    rw [hsmul]
    exact map_zero _
  have hpos : 0 < Nat.card (MulAction.fixedPoints Gal(M/E)
      (ToType (N.obj.obj (op (etaleObj E M))))) := by
    have : Nonempty (MulAction.fixedPoints Gal(M/E) (ToType (N.obj.obj (op (etaleObj E M))))) :=
      ⟨⟨0, h0⟩⟩
    exact Nat.card_pos
  have hge : 2 ≤ Nat.card (MulAction.fixedPoints Gal(M/E)
      (ToType (N.obj.obj (op (etaleObj E M))))) :=
    le_trans (Fact.out : ℓ.Prime).two_le (Nat.le_of_dvd hpos hdvd')
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton (MulAction.fixedPoints Gal(M/E)
      (ToType (N.obj.obj (op (etaleObj E M))))) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have hz : ∀ c : MulAction.fixedPoints Gal(M/E) (ToType (N.obj.obj (op (etaleObj E M)))),
        (c : ToType (N.obj.obj (op (etaleObj E M)))) = 0 := by
      intro c
      by_contra hc
      obtain ⟨σ, hσ⟩ := hcon c hc
      exact hσ ((hsmul σ c).symm.trans (c.2 σ))
    rw [hz a, hz b]
  have := Finite.card_le_one_iff_subsingleton.2 hsub
  omega

end WeilConjectures.TraceFormula.Finiteness
end

end
