-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.degree_of_class_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:14.245274+00:00
-- url     : https://prove2.me/submissions/e2b5eb84-6545-46da-a7eb-b18059aa873b

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.degree_of_class_germ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Reading a degree through a germ -/
theorem _root_.solution (m : ℕ) [NeZero m]
    {B C D T : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup T]
    (a : ULift.{1} (ZMod m) →+ C) (b : ULift.{1} (ZMod m) →+ B)
    (d : B →+ D) (r : T →+ D) (e : T →+ ZMod m) (t : B →+ C)
    (hb : Function.Surjective b) (hr : Function.Injective r) (x₀ : T)
    (hc : d (b ⟨1⟩) = r x₀) (hd : e x₀ = -1) (ht : t (b ⟨1⟩) = -a ⟨1⟩)
    (z : B) (x : T) (h : d z = r x) : t z = a ⟨e x⟩ := by
  have h₀ : t (b ⟨1⟩) = a ⟨e x₀⟩ := by
    rw [ht, hd]
    exact (map_neg a ⟨1⟩).symm
  obtain ⟨⟨y⟩, rfl⟩ := hb z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  have hn : (⟨(n : ZMod m)⟩ : ULift.{1} (ZMod m)) = n • ⟨1⟩ := by
    apply ULift.ext
    exact (zsmul_one n).symm
  rw [hn, map_zsmul b, map_zsmul d, hc, ← map_zsmul r] at h
  rw [hn, hr h.symm, map_zsmul b, map_zsmul t, h₀, map_zsmul e, ← map_zsmul a]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end
