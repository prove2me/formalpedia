-- Prove2me | solution 1 for P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:52.792547+00:00
-- url     : https://prove2.me/submissions/0835de1d-b43a-4d7a-b213-02942659c62a

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
public import Theorems.hex_a0.hex_ca.Thm_P2M_WeylAlgebra_rep___03ac3c633eea
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (p q : MvPolynomial σ R) : rep R σ (ι R σ p) q = p * q := by
  simp [rep_ι]
end WeylAlgebra
