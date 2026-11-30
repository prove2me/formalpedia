-- Prove2me | Theorems.hex_12.hex_32.Thm_PrimeLocal_dvd_discr_and_dvd_c4_iff_hasAdditiveReduction
-- name    : PrimeLocal.dvd_discr_and_dvd_c4_iff_hasAdditiveReduction
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-14T23:58:30.925685+00:00
-- url     : https://prove2.me/theorems/1232cadf-e420-455e-a253-907ee7a270d9
-- title:
--   Additive reduction criterion at a prime
-- statement:
--   For an integral Weierstrass model that is minimal at q, the reduction at q is additive if and only if q divides both the discriminant and c4.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_frey_no_cofixed_large.lean

import Mathlib
import Definitions.hex_97.hex_2b.Def_EllipticCurve_ZeroComponentAt
import Definitions.hex_35.hex_2c.Def_FLTPrelim_GaloisRep
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_4c.hex_53.Def_FLTPrelim_CofixedLine

set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine NNReal

namespace PrimeLocal
theorem dvd_discr_and_dvd_c4_iff_hasAdditiveReduction (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime] [WeierstrassCurve.IsMinimal ℤ_[q] (W.map (Int.castRingHom ℚ_[q]))] : (W.map (Int.castRingHom ℚ_[q])).HasAdditiveReduction ℤ_[q] ↔ ((q : ℤ) ∣ W.Δ ∧ (q : ℤ) ∣ W.c₄) := by sorry
end PrimeLocal
