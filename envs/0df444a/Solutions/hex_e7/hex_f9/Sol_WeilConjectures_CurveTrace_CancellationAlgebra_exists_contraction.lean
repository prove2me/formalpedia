-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CancellationAlgebra.exists_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:04.916454+00:00
-- url     : https://prove2.me/submissions/34296290-6303-4929-b8ef-53745c1958d4

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_fb.hex_1a.Def_WeilConjectures_CurveTrace_PerfectCancellationAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CancellationAlgebra.exists_contraction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.CancellationAlgebra

variable {R : Type} [Ring R] (I : ModuleCat.{1} R) (T : Submodule R I)
  (r : I →ₗ[R] T) (hr : r.comp T.subtype = LinearMap.id)

variable (N : ModuleCat.{1} R) (d : I →ₗ[R] N) (hk : LinearMap.ker d ≤ T)

include r hr hk in
/-- A partial contraction with finite defect -/
theorem _root_.solution [Module.Injective R I] [Finite T] :
    ∃ h : N →ₗ[R] I, h.comp (d.comp h) = h ∧ Finite (LinearMap.id - h.comp d).range := by
  let J := LinearMap.ker r
  let : Module.Injective R J := complement_injective I T r hr
  obtain ⟨p, hp⟩ := Module.Injective.extension_property R J J N
    (d.comp J.subtype) (complement_d_injective I T r hr N d hk) LinearMap.id
  let h := J.subtype.comp p
  have hJ (x : J) : h (d x.val) = x.val := by
    exact congrArg Subtype.val (DFunLike.congr_fun hp x)
  have hh : h.comp (d.comp h) = h := by
    apply LinearMap.ext
    intro x
    exact hJ (p x)
  let e : I →ₗ[R] I := LinearMap.id - h.comp d
  have he (x : I) : e (r x).val = e x := by
    have hz := hJ (complementProjection I T r hr x)
    change h (d (x - (r x).val)) = x - (r x).val at hz
    change (r x).val - h (d (r x).val) = x - h (d x)
    rw [map_sub, map_sub] at hz
    exact (sub_eq_sub_iff_add_eq_add).2 (by
      apply (sub_eq_sub_iff_add_eq_add).1 at hz
      simpa only [add_comm, add_left_comm, add_assoc] using hz)
  let f : T → e.range := fun x => ⟨e x.val, ⟨x.val, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨r x, Subtype.ext (he x)⟩
  exact ⟨h, hh, Finite.of_surjective f hf⟩

end WeilConjectures.CurveTrace.CancellationAlgebra
end

end
