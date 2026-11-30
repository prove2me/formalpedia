-- Prove2me | solution 1 for Formalism.MainNotions.SchurIrreducible.dvLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:54.446266+00:00
-- url     : https://prove2.me/submissions/22d25f14-e10d-4f4c-b27e-a173a486a66d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Theorems.hex_9b.hex_3c.Thm_Formalism_MainNotions_SchurIrreducible_etaV_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurIrreducible
open Matrix MeasureTheory
open Formalism.BasicNotions.TH
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.SchurIrreducible
theorem _root_.solution (n t : ℕ) (w : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    dvLoc (E := E) n (n + t) w s = ∏ i ∈ Finset.Icc 1 n,
      (1 - (etaV (E := E) w) ^ (t + i) * (qNorm w : ℂ) ^ (-(2 * s + i)))⁻¹ := by
  unfold dvLoc
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Finset.mem_Icc.mp hi).2
  have h : n + t + n - i = (t + i) + 2 * (n - i) := by omega
  rw [h, pow_add, pow_mul, etaV_sq, one_pow, mul_one]
end Formalism.MainNotions.SchurIrreducible
