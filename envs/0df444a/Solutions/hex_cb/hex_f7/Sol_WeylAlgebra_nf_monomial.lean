-- Prove2me | solution 1 for WeylAlgebra.nf_monomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:04:27.846912+00:00
-- url     : https://prove2.me/submissions/9f83471d-7b78-4f01-a637-0e7d3219df2e

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
namespace WeylAlgebra
theorem _root_.solution (b : σ →₀ ℕ) (c : MvPolynomial σ R) :
    nf (monomial b c) = ι R σ c * η R σ (monomial b 1) := by
  change Finsupp.liftAddHom _ (Finsupp.single b c) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl
end WeylAlgebra
