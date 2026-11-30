-- Prove2me | solution 1 for WeylAlgebra.rep_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:17:24.77071+00:00
-- url     : https://prove2.me/submissions/231147a0-39a8-4da4-8c79-21ead8bfce5a

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_84.hex_26.Thm_WeylAlgebra_nf_surjective
public import Theorems.hex_7f.hex_d3.Thm_WeylAlgebra_eq_zero_of_rep_nf

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]
namespace WeylAlgebra
theorem _root_.solution : Function.Injective (rep R σ) := by
  refine (injective_iff_map_eq_zero (rep R σ)).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := nf_surjective z
  rw [eq_zero_of_rep_nf P hz, map_zero]
end WeylAlgebra
