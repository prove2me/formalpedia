-- Prove2me | Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
-- name    : SphereOddDegree.inducedOnRP_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:30:54.999426+00:00
-- url     : https://prove2.me/theorems/02118310-f711-5024-ab51-d780babc79c2
-- title:
--   Sphere Odd Degree: induced On RP proj
-- statement:
--   The defining computation rule of the descended map, as a `simp` lemma:
--   `inducedOnRP f hf (proj n x) = proj n (f x)`. This is the single-point form of
--   `inducedOnRP_comm`, tagged `@[simp]` so that `simp` automatically pushes the
--   descended map through `proj n` to the odd map `f` upstairs.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L243-L249
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L243-L249

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_proj
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f)
  (x : Sphere n) :
  inducedOnRP f hf (proj n x) = proj n (f x) := by sorry

attribute [defeq] SphereOddDegree.inducedOnRP_proj
