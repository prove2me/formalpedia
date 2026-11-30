-- Prove2me | solution 1 for CompanionTheory.D.DSIC.qdet_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:57.469677+00:00
-- url     : https://prove2.me/submissions/732c484c-d493-4ca9-a06a-7ad9afbeb4fc

import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_6b.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_Spread
import Theorems.hex_f0.hex_e5.Thm_CompanionTheory_D_DSIC_map_qminor
import Theorems.hex_79.hex_55.Thm_CompanionTheory_D_DSIC_qminor_mem
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_35.hex_0a.Thm_Formalism_FourierDecayAlt_P_star_quantum_minor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.DSIC
open Formalism.REAL Formalism.FourierDecayAlt.Q
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace CompanionTheory.D.DSIC
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E)
    (hU : IsUnitary ε E) (w : ℂ) (x y : V) : ⟪qdet E w x, y⟫_ℂ = ⟪x, qdet E (star w) y⟫_ℂ := by
  let e : Fin n → ℤˣ := fun a => if ε a then 1 else -1
  let P : Fin n → Fin n → Pr V := fun a b => mkP (E a b) ((sgn ε a b : ℂ) • E b a)
  have hP : GlRel P := by
    intro a b c d
    have h1 := hE a b c d
    have h2 := hE d c b a
    refine Prod.ext ?_ (MulOpposite.unop_injective ?_)
    · show E a b * E c d - E c d * E a b = (if b = c then P a d else 0).1 - (if d = a then P c b else 0).1
      rw [h1]
      congr 1 <;> split_ifs <;> rfl
    · show ((sgn ε c d : ℂ) • E d c) * ((sgn ε a b : ℂ) • E b a) - ((sgn ε a b : ℂ) • E b a) * ((sgn ε c d : ℂ) • E d c) =
        ((if b = c then P a d else 0).2).unop - ((if d = a then P c b else 0).2).unop
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (sgn ε a b : ℂ), ← smul_sub, h2, smul_sub]
      congr 1
      · by_cases h : b = c
        · subst h
          simp only [if_true, P, mkP, MulOpposite.unop_op, sgn]
          congr 1
          cases ε a <;> cases ε b <;> cases ε d <;> simp
        · rw [if_neg h, if_neg (Ne.symm h), smul_zero]; rfl
      · by_cases h : d = a
        · subst h
          simp only [if_true, P, mkP, MulOpposite.unop_op, sgn]
          congr 1
          cases ε c <;> cases ε b <;> cases ε d <;> simp
        · rw [if_neg h, if_neg (Ne.symm h), smul_zero]; rfl
  have hs : ∀ a b, star (P a b) = (((e a * e b : ℤˣ) : ℤ) : Pr V) * P b a := by
    intro a b
    by_cases h : ε a = ε b
    · have : e a * e b = 1 := by simp only [e, h]; split_ifs <;> simp
      rw [this]
      simp only [Units.val_one, Int.cast_one, one_mul, P, sgn, h, if_true, Complex.ofReal_one, one_smul]
      rfl
    · have : e a * e b = -1 := by
        simp only [e]; revert h; cases ε a <;> cases ε b <;> simp
      rw [this]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, P, sgn, h, Ne.symm h,
        if_false, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
      show mkP (-E b a) (E a b) = mkP (-E b a) (- -E a b)
      rw [neg_neg]
  have h := Formalism.FourierDecayAlt.P.star_quantum_minor (Pr V) n n P e hP hs id id w
  rw [Int.units_mul_self] at h
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  have hm := qminor_mem (adjPairs V) P (fun a b x y => by
    show ⟪E a b x, y⟫_ℂ = ⟪x, (sgn ε a b : ℂ) • E b a y⟫_ℂ
    rw [hU, inner_smul_right]) id id w x y
  have e1 : ∀ u, (qminor P id id u).1 = qdet E u := fun u => map_qminor (fstP V) P id id u
  have e2 : (qminor P id id w).2.unop = qdet E (star w) := by
    rw [← e1, ← h]; rfl
  rw [← e1, hm, e2]
end CompanionTheory.D.DSIC
