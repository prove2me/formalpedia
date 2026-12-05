-- Prove2me | solution 1 for GlobalTheory.SatBcInj.eq_zero_of_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:52:14.011193+00:00
-- url     : https://prove2.me/submissions/fbf1e3ed-5d34-442b-a0f0-6491f298a3f1

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_73.hex_b6.Thm_GlobalTheory_LFun_Orbit_exists_dom
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
namespace GlobalTheory.SatBcInj
theorem _root_.solution (H : (Fin m → ℤ) → ℕ) (c : (Fin m → ℤ) → (Fin m → ℤ) →₀ ℂ)
    (hcoef : ∀ d, Dom d → ∀ w a, c d (coact w a) = c d a) (hself : ∀ d, Dom d → c d d ≠ 0)
    (htri : ∀ d a, Dom d → Dom a → c d a ≠ 0 → a = d ∨ H a < H d) (S : (Fin m → ℤ) → ℂ)
    (hS : ∀ w a, S (coact w a) = S a) (h : ∀ d, Dom d → ∑ a ∈ (c d).support, c d a * S a = 0) :
    ∀ d, Dom d → S d = 0 := fun d => by
  classical
  induction hk : H d using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    intro hd
    have h3 := h d hd
    rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl (g := fun _ => c d d * S d),
      Finset.sum_const, smul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
    · refine (mul_eq_zero.1 (h3.elim (fun h4 => ?_) id)).resolve_left (hself d hd)
      exact not_not.1 (h4 (Finsupp.mem_support_iff.2 (hself d hd)))
    · intro a ha
      obtain ⟨w, hw⟩ := exists_dom a
      have h5 := (Finset.mem_filter.1 ha).2
      rw [← hcoef d hd w a, ← hS w a] at h5 ⊢
      rcases htri d _ hd hw (left_ne_zero_of_mul h5) with e | e
      · rw [e]
      · exact absurd (ih _ (hk ▸ e) _ rfl hw) (right_ne_zero_of_mul h5)
end GlobalTheory.SatBcInj
