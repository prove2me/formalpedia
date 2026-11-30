-- Prove2me | solution 1 for Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.trunc_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:38.081455+00:00
-- url     : https://prove2.me/submissions/411139f2-f30c-484b-92d9-63cdcb52daa2

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
theorem _root_.solution (a : PowerSeries O) (k : ℕ) :
    ∃ b, a = (trunc k a : PowerSeries O) + X ^ k * b := by
  have hd : (X : PowerSeries O) ^ k ∣ a - (trunc k a : PowerSeries O) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
  obtain ⟨b, hb⟩ := hd
  exact ⟨b, by rw [← hb]; ring⟩
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
