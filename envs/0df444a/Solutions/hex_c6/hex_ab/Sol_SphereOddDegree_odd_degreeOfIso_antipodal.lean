-- Prove2me | solution 1 for SphereOddDegree.odd_degreeOfIso_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:14:42.290643+00:00
-- url     : https://prove2.me/submissions/258a3ad4-a4e0-450e-866e-9693579cdadb

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_18.hex_33.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) :
    Odd (degreeOfIso e (antipodal n)) := by
  rcases degreeOfIso_antipodal_eq_one_or_neg_one e with h | h <;> rw [h] <;> decide
end SphereOddDegree
