-- Prove2me | solution 1 for SYZ.character_lattice_product
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:39.237024+00:00
-- url     : https://prove2.me/submissions/b6b940f5-6e35-4b41-844e-5be085589905

import Definitions.hex_0d.hex_4c.Def_SYZ

set_option autoImplicit false

theorem solution (r s : ℕ) :
    Nonempty (SYZ.CharLattice (r + s) ≃ₗ[ℤ]
      SYZ.CharLattice r × SYZ.CharLattice s) := by
  let e : SYZ.Fibre (r + s) ≃ₗ[ℤ] SYZ.Fibre r × SYZ.Fibre s :=
    (LinearEquiv.piCongrLeft ℤ (fun _ : Fin r ⊕ Fin s => ℤ)
      (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).symm).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) ℤ ℤ)
  exact ⟨(SYZ.charEquiv (r + s)).trans
    (e.trans ((SYZ.charEquiv r).symm.prodCongr (SYZ.charEquiv s).symm))⟩
