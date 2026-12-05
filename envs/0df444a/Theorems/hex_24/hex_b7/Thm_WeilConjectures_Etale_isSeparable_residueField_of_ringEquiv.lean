-- Prove2me | Theorems.hex_24.hex_b7.Thm_WeilConjectures_Etale_isSeparable_residueField_of_ringEquiv
-- name    : WeilConjectures.Etale.isSeparable_residueField_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:46.523714+00:00
-- url     : https://prove2.me/theorems/24b721c1-dd1c-5559-9294-26d4b54ee62f
-- title:
--   Separability of residue field extensions is invariant under isomorphism
-- statement:
--   Given local maps $R\to S$, $R'\to S'$ of local rings and isomorphisms $R\cong R'$, $S\cong S'$ compatible with them, if the residue field extension of $R\to S$ is separable, so is that of $R'\to S'$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing

theorem WeilConjectures.Etale.isSeparable_residueField_of_ringEquiv
    {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing R'] [IsLocalRing S']
    [Algebra R S] [Algebra R' S'] [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap R' S')]
    (φ : R ≃+* R') (ψ : S ≃+* S')
    (hc : (algebraMap R' S').comp φ.toRingHom = ψ.toRingHom.comp (algebraMap R S))
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    Algebra.IsSeparable (ResidueField R') (ResidueField S') := by sorry
