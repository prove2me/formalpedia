-- Prove2me | Theorems.hex_05.hex_50.Thm_SphereOddDegree_classifyingHom_inducedOnRP_naturality
-- name    : SphereOddDegree.classifyingHom_inducedOnRP_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:08:19.749098+00:00
-- url     : https://prove2.me/theorems/05501a5c-369c-53fc-baab-601c8db4efe4
-- title:
--   Sphere Odd Degree: classifying Hom induced On RP naturality
-- statement:
--   **Naturality of the classifying homomorphism under a descended odd map.**
--   The descended odd map `fbar = inducedOnRP f hf` acts trivially on the monodromy
--   classifying homomorphism: precomposing the classifying homomorphism at `fbar x`
--   with the induced map on `π₁` recovers the classifying homomorphism at `x`,
--   ```text
--   classifyingHom n (fbar x) ∘ (π₁ map fbar) = classifyingHom n x.
--   ```
--   This is the fundamental-group form of the eventual cohomological identity
--   `fbar^*(α) = α`: the parity of a loop's monodromy is preserved by the descended
--   odd map, because `f` restricts to a bijection of fibres and parity is a
--   conjugation invariant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L337-L348
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L337-L348

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHom_inducedOnRP_naturality (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (x : RP n) :
    (classifyingHom n (inducedOnRP f hf x)).comp
        (FundamentalGroup.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩ x)
      = classifyingHom n x := by sorry
