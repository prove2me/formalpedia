-- Prove2me | solution 1 for commute_aevalComm_aevalComm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:20:58.869202+00:00
-- url     : https://prove2.me/submissions/d8962b1e-aec2-44dc-9bde-4d2d2728819b

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_c4.hex_51.Thm_commute_aevalComm

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]
variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))
theorem _root_.solution (p q : MvPolynomial σ R) :
    Commute (aevalComm f h p) (aevalComm f h q) := by
  exact commute_aevalComm f h (fun i => (commute_aevalComm f h (fun j => h i j) p).symm) q
