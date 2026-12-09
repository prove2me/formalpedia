-- Prove2me | solution 1 for DynamicDiameterCore.anchor_factor_two_diameter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:38:01.579587+00:00
-- url     : https://prove2.me/submissions/06f67658-5cf7-4fb7-af85-98227e426354

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem solution {X : Type} (dist : X → X → Int) (S : X → Prop)
    (hsym : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (p : X) (R : Int) (hR : ∀ x, S x → dist p x ≤ R) :
    ∀ x y, S x → S y → dist x y ≤ 2 * R := by
  intro x y hx hy
  have h1 := htri x p y
  have h2 := hR x hx
  have h3 := hR y hy
  rw [hsym x p] at h1
  omega
