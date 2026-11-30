-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.wedge_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:00.158158+00:00
-- url     : https://prove2.me/submissions/916ecfe8-94c4-4d73-99f6-7c8b603ed093

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_9d.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_sum_split
import Theorems.hex_ae.hex_00.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_erase_na
import Theorems.hex_44.hex_80.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jt_erase_na
import Theorems.hex_95.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_B2_card_filter_na
import Theorems.hex_35.hex_44.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_of_Ord
import Theorems.hex_c7.hex_14.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution {o cost : ℕ} {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {pl : Finset (Fin r) → MvPolynomial σ R}
    {tn : Finset (Fin K) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    (hD : ∀ J, weightedHomogeneousComponent wv o (Kj J) = pl (Jp J) * tn (Jt J))
    (hyt : ∀ b, IsW wv (y (Fin.natAdd r b)) cost)
    (hoff : ∀ J, ∀ a ∈ Jp J, ∀ e,
      Ord wv (cost + o + 1) ((-1) ^ e * y (Fin.castAdd K a) * Kj (J.erase (Fin.castAdd K a))))
    (J : Finset (Fin (r + K))) :
    weightedHomogeneousComponent wv (cost + o) (wedgeR y Kj J) =
      pl (Jp J) * wedgeR (fun b => y (Fin.natAdd r b)) tn (Jt J) := by
  unfold wedgeR
  rw [sum_split, map_add, map_sum, map_sum,
    Finset.sum_eq_zero (fun a ha => cmp_of_Ord (hoff J a ha _) (Nat.lt_succ_self _)), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [cmp_term o _ (hyt b), hD, Jp_erase_na, Jt_erase_na, card_filter_na]
  ring
end Formalism.MainNotions.LemmaBAlt.B2
