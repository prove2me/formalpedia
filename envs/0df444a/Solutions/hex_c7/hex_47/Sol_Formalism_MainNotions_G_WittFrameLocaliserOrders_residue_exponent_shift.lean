-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_exponent_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:44:34.477008+00:00
-- url     : https://prove2.me/submissions/a461d840-6351-43e5-9b57-800acf39fe5c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (n' : ℕ) [NeZero n'] (A s : ℤ) (h : A < s) :
    ∃ t : ℕ, (A % (n' : ℤ)).toNat + (s - A).toNat = (s % (n' : ℤ)).toNat + n' * t := by
  have hn0 : (0 : ℤ) < (n' : ℤ) := by exact_mod_cast NeZero.pos n'
  have h0 := Int.emod_nonneg A hn0.ne'
  have hN : (((A % (n' : ℤ)).toNat + (s - A).toNat : ℕ) : ℤ) = A % (n' : ℤ) + (s - A) := by
    rw [Nat.cast_add, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by omega)]
  have hmod : ((((A % (n' : ℤ)).toNat + (s - A).toNat) % n' : ℕ) : ℤ) = s % (n' : ℤ) := by
    rw [Int.natCast_mod, hN, Int.emod_add_emod]
    congr 1
    ring
  refine ⟨((A % (n' : ℤ)).toNat + (s - A).toNat) / n', ?_⟩
  rw [← hmod, Int.toNat_natCast]
  exact (Nat.mod_add_div _ _).symm
end Formalism.MainNotions.G.WittFrameLocaliserOrders
