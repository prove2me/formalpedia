-- Prove2me | solution 1 for commute_aevalComm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:26.900622+00:00
-- url     : https://prove2.me/submissions/c8e68436-2b87-49f9-96d8-d670fa50c6f1

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]
variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))
theorem _root_.solution {a : A} (ha : ∀ i, Commute a (f i)) (p : MvPolynomial σ R) :
    Commute a (aevalComm f h p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [AlgHom.commutes] using Algebra.commute_algebraMap_right r a
  | add p q hp hq => simpa using hp.add_right hq
  | mul_X p i hp => simpa using hp.mul_right (ha i)
