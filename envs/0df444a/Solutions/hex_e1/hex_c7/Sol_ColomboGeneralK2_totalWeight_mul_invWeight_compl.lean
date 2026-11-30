-- Prove2me | solution 1 for ColomboGeneralK2.totalWeight_mul_invWeight_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:53.255007+00:00
-- url     : https://prove2.me/submissions/d6aa307c-72cd-4ff8-a5f7-bf593a47601f

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement

set_option autoImplicit true
open ColomboGeneralK2
variable {K : Type*} [Field K]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (w : Fin (m + 2) → K) (hw : ∀ t, w t ≠ 0)
    (S : Finset (Fin (m + 2))) :
    (∏ t, w t) * (∏ t ∈ Sᶜ, (w t)⁻¹) = ∏ t ∈ S, w t := by
  rw [← Finset.prod_mul_prod_compl S w]
  rw [Finset.prod_inv_distrib]
  have hc : (∏ t ∈ Sᶜ, w t) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun t ht ↦ hw t
  rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
end ColomboGeneralK2
