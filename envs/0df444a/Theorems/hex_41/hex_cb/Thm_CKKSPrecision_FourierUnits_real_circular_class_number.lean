-- Prove2me | Theorems.hex_41.hex_cb.Thm_CKKSPrecision_FourierUnits_real_circular_class_number
-- name    : CKKSPrecision.FourierUnits.real_circular_class_number
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:18:19.262492+00:00
-- url     : https://prove2.me/theorems/41cbccb9-fa11-5e4f-a801-34539068df0f
-- title:
--   Class number formula for the real circular units at prime-power conductor
-- statement:
--   In the prime-power cyclotomic field the ordinary class number of the real subfield Q(ζ+ζ⁻¹) equals the index in the real units of their intersection with the circular unit group. The latter group uses the published generators −1, ζ and the nonzero differences 1−ζᵃ. This is the real circular-unit index theorem in the platform’s arithmetic model.
-- source:
--   Cramer, Ducas, Peikert and Regev, “Recovering Short Generators of Principal Ideals in Cyclotomic Rings”, Appendix A, proof of Theorem 2.8. https://web.eecs.umich.edu/~cpeikert/pubs/logunit.pdf#page=22 See also Washington, Introduction to Cyclotomic Fields, second edition, Theorem 8.2.

import Definitions.hex_fb.hex_c9.Def_CKKSPrecision_FourierUnits_arithmetic_model

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits

open scoped NumberField

theorem real_circular_class_number (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ)) :
    let Eplus := (NumberField.IsCMField.realUnits (K m)).map
      (Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom)
    ((cyclotomicUnits m) ⊓ Eplus).relIndex Eplus = realClassNumber m := by sorry

end CKKSPrecision.FourierUnits
