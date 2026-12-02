-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:54.790523+00:00
-- url     : https://prove2.me/submissions/3e89c357-cc07-42dc-9def-9b4bf3d7f307

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_02.hex_36.Thm_Formalism_L2_FormalSeriesBounds_VS_fin_two_ne_one_sub
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (o o' : Orb) (g g' : Fin 2) (μ : WVO (IS I0) → C) :
    ∑ col, lamG' Y p o col g * (lamG Y p o' col g' * (μ * ind (o', g'))) =
      if (o', g') = (o, 1 - g) then μ * ind (o', g') else 0 := by
  funext w
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply]
  by_cases hw : (w.1, w.2.1) = (o', g')
  · have h1 : w.1 = o' := (Prod.mk.inj hw).1
    by_cases ho : o' = o
    · have h2 : w.1 = o := h1.trans ho
      have e : ∀ col, lamG' Y p o col g w * (lamG Y p o' col g' w * (μ w * ind (o', g') w)) =
          ((p w.1).gm (tyW Y p w + (p w.1).hd) col g * (p w.1).gm (tyW Y p w) col g') * (μ w * ind (o', g') w) := by
        intro col
        unfold lamG' lamG
        rw [if_pos h2, if_pos h1]
        ring
      rw [Finset.sum_congr rfl fun col _ => e col, ← Finset.sum_mul, (p w.1).gm_hyp]
      by_cases hg : g = g'
      · rw [if_pos hg, zero_mul, if_neg fun h => (fin_two_ne_one_sub g g').1 hg.symm (Prod.mk.inj h).2.symm]
        rfl
      · rw [if_neg hg, one_mul, if_pos (Prod.ext ho (not_not.1 fun e => hg ((fin_two_ne_one_sub g g').2 fun e' => e e'.symm).symm))]
        rfl
    · have e : ∀ col, lamG' Y p o col g w * (lamG Y p o' col g' w * (μ w * ind (o', g') w)) = 0 := by
        intro col
        unfold lamG'
        rw [if_neg fun h => ho (h1.symm.trans h), zero_mul]
      rw [Finset.sum_eq_zero fun col _ => e col, if_neg fun h => ho (Prod.mk.inj h).1]
      rfl
  · have e : (ind (o', g') : WVO (IS I0) → C) w = 0 := if_neg hw
    simp only [e, mul_zero, Finset.sum_const_zero]
    split_ifs
    · rw [Pi.mul_apply, e, mul_zero]
    · rfl
end Formalism.L2.FormalSeriesBounds.VS
