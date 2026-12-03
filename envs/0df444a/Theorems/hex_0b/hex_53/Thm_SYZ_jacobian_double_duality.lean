-- Prove2me | Theorems.hex_0b.hex_53.Thm_SYZ_jacobian_double_duality
-- name    : SYZ.jacobian_double_duality
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T16:42:17.714857+00:00
-- url     : https://prove2.me/theorems/0b533c61-8ceb-43d9-9620-8368c1e4352b
-- title:
--   The Jacobian double duality: Fibre r ≃ₗ[ℤ] DoubleDual r (goal)
-- statement:
--   Goal: the Jacobian double duality - the fibre lattice is isomorphic to its double dual: 'the duality is encoded in the fact that Jac(Jac(T))=T so T and T^ are indeed dual under this construction'.  Formally: Nonempty (Fibre r =ll= DoubleDual r), i.e. Z^r =ll= Hom(Hom(Z^r, Z), Z) over Z.  Route: compose the Jacobian duality charEquiv (CharLattice =ll= Fibre) with its dual map (CharLattice =ll= DoubleDual) - keeping the contravariance straight: the dual of the equivalence CharLattice =ll= Fibre gives CharLattice =ll= DoubleDual, and composing Fibre =ll= CharLattice with it lands on DoubleDual.
-- source:
--   Wikipedia, SYZ conjecture, https://en.wikipedia.org/wiki/SYZ_conjecture (source of the quoted statements, reproduced verbatim in the definition file) ('the duality is encoded in the fact that Jac(Jac(T))=T so T and T̂ are indeed dual under this construction'; 'The Jacobian variety T̂ has the important interpretation as the moduli space of line bundles on T.')

import Mathlib
import Definitions.hex_0d.hex_4c.Def_SYZ

/-!
Goal: the Jacobian double duality — "the duality is encoded in the fact that
Jac(Jac(T))=T so T and T̂ are indeed dual under this construction".  The character
lattice of the dual torus (the double dual of the fibre lattice) is isomorphic to the
fibre lattice itself.  Route: compose the Jacobian duality charEquiv (fibre lattice ≃
character lattice) with its dual map (character lattice ≃ double dual), which by the
dual-basis construction is again the standard duality of a free rank-r abelian group.
-/

namespace SYZ

theorem jacobian_double_duality (r : ℕ) :
    Nonempty (SYZ.Fibre r ≃ₗ[ℤ] SYZ.DoubleDual r) := by sorry

end SYZ
