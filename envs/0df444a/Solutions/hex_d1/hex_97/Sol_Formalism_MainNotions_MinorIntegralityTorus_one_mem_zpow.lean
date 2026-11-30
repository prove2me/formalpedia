-- Prove2me | solution 1 for Formalism.MainNotions.MinorIntegralityTorus.one_mem_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:41:51.759711+00:00
-- url     : https://prove2.me/submissions/ec4f3669-1a91-4909-8672-42cf5e9f718a

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
namespace Formalism.MainNotions.MinorIntegralityTorus
theorem _root_.solution {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (hI : I ≠ ⊥) (n : ℕ) :
    (1 : K) ∈ ((I : FractionalIdeal (nonZeroDivisors R) K) ^ (-(n : ℤ))) := by
  rw [zpow_neg, zpow_natCast]
  have hne : ((I : FractionalIdeal (nonZeroDivisors R) K) ^ n) ≠ 0 :=
    pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  rw [FractionalIdeal.mem_inv_iff hne]
  intro y hy
  rw [one_mul]
  have hle : ((I : FractionalIdeal (nonZeroDivisors R) K) ^ n) ≤ 1 := by
    rw [← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one
  exact hle hy
end Formalism.MainNotions.MinorIntegralityTorus
