-- Prove2me | Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
-- name    : WeilConjectures.ArtinApprox.pairHenselization_algHom_ext
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:25.862417+00:00
-- url     : https://prove2.me/theorems/1ccfe6a5-938a-52a1-ba4c-233e6550539a
-- title:
--   Maps out of the henselization to a henselian local ring are unique
-- statement:
--   Let $A^h$ be the henselization of $(A,I)$ and $R$ a henselian local $A$-algebra with $IR\subseteq\mathfrak m_R$. Any two $A$-algebra maps $A^h\to R$ are equal.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)
variable {R : Type u} [CommRing R] [Algebra A R]
variable {I}
variable [HenselianLocalRing R] (hIR : I.map (algebraMap A R) ≤ maximalIdeal R)
include hIR

theorem WeilConjectures.ArtinApprox.pairHenselization_algHom_ext (ψ₁ ψ₂ : pairHenselization I →ₐ[A] R) : ψ₁ = ψ₂ := by sorry
