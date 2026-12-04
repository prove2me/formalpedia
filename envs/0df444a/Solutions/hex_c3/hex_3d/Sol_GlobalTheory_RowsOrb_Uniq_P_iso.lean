-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.P_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:15:18.191404+00:00
-- url     : https://prove2.me/submissions/180f9bfb-8f3e-4fdc-ae5a-ed4c8cc97f55

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_c8.hex_ce.Thm_GlobalTheory_RowsOrb_Uniq_star_pair
import Theorems.hex_ab.hex_b4.Thm_GlobalTheory_RowsOrb_Uniq_pair_sum_zero
import Theorems.hex_ae.hex_54.Thm_GlobalTheory_RowsOrb_Uniq_pair_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution (hh : ∀ x y, star (h x y) = h y x) {e : Fin r → V} (hee : ∀ a b, h (e a) (e b) = 0)
    {u u' : V} (hu : ∀ a, h (e a) u = 0) (hu' : ∀ a, h (e a) u' = 0) (s s' : Fin r → K) :
    h (u - ∑ a, s a • e a) (u' - ∑ a, s' a • e a) = h u u' := by
  have h1 : ∀ a, h u (e a) = 0 := fun a => star_pair hh (hu a)
  have h2 : ∀ a, h (e a) (u' - ∑ b, s' b • e b) = 0 := by
    intro a; rw [map_sub, hu', pair_sum_zero (hee a), sub_zero]
  rw [LinearMap.map_sub₂, pair_first s e, map_sub (h u), pair_sum_zero h1, sub_zero,
    Finset.sum_eq_zero (fun a _ => by rw [h2 a, mul_zero]), sub_zero]
end GlobalTheory.RowsOrb.Uniq
