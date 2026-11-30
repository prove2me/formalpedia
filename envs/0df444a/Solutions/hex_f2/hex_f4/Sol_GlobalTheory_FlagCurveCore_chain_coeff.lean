-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.chain_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:35:33.573844+00:00
-- url     : https://prove2.me/submissions/c568dc2c-475c-4b80-a6ce-0d7531474408

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_29.hex_9c.Thm_GlobalTheory_FlagCurveCore_splitAt_self
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_FlagCurveCore_splitAt_ne
import Theorems.hex_cc.hex_7b.Thm_GlobalTheory_FlagCurveCore_splitAt_C
import Theorems.hex_cc.hex_81.Thm_GlobalTheory_FlagCurveCore_coeff_splitAt
import Theorems.hex_ff.hex_92.Thm_GlobalTheory_FlagCurveCore_coProd_union
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_FlagCurveCore_coProd_map
import Theorems.hex_a9.hex_24.Thm_GlobalTheory_FlagCurveCore_coeff_prod_card
import Theorems.hex_81.hex_11.Thm_GlobalTheory_FlagCurveCore_coeff_coProd_card
import Theorems.hex_58.hex_d7.Thm_GlobalTheory_FlagCurveCore_coeff_coProd_pred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution (blk : σ → β) (pos : σ → ℕ) (hinj : ∀ a b, blk a = blk b → pos a = pos b → a = b)
    (s : Finset σ) :
    coeff (chExp blk pos s) (∏ p ∈ chPairs blk pos s, dif p) = 1 ∧
      ∀ c : β → ℝ, coeff (chExp blk pos s) ((∑ x ∈ s, C (c (blk x)) * X x) * coProd (chPairs blk pos s) dif) =
        ∑ x ∈ s, c (blk x) - ∑ b ∈ s.image blk, c b := by
  induction s using Finset.induction_on_min_value pos with
  | empty => simp [chExp, chPairs]
  | insert z s hz hmin ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set P := s.filter fun b => blk b = blk z with hP
    let g : σ ↪ σ × σ := ⟨fun b => (z, b), fun a b h => (Prod.mk.inj h).2⟩
    have hg : ∀ b, g b = (z, b) := fun _ => rfl
    have hW : chPairs blk pos (insert z s) = chPairs blk pos s ∪ P.map g := by
      ext ⟨a, b⟩
      simp only [chPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hP,
        hg, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, h1, h2⟩
        · omega
        · exact Or.inr ⟨b, ⟨hb, h1.symm⟩, rfl, rfl⟩
        · have := hmin a ha; omega
        · exact Or.inl ⟨⟨ha, hb⟩, h1, h2⟩
      · rintro (⟨⟨ha, hb⟩, h1, h2⟩ | ⟨x, ⟨hx, h1⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, h1, h2⟩
        · refine ⟨⟨Or.inl rfl, Or.inr hx⟩, h1.symm, lt_of_le_of_ne (hmin x hx) fun h => hz ?_⟩
          rw [hinj _ _ h1.symm h]; exact hx
    have hmem : ∀ p ∈ chPairs blk pos s, p.1 ≠ z ∧ p.2 ≠ z := by
      intro p hp
      simp only [chPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨fun h => hz (h ▸ hp.1.1), fun h => hz (h ▸ hp.1.2)⟩
    have hdisj : Disjoint (chPairs blk pos s) (P.map g) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hq
      exact (hmem _ hp).1 rfl
    have hE : chExp blk pos (insert z s) = chExp blk pos s + Finsupp.single z P.card := by
      rw [chExp, hW, Finset.sum_union hdisj, Finset.sum_map, chExp]
      simp [hg]
    have hE0 : chExp blk pos s z = 0 := by
      rw [chExp, Finsupp.finset_sum_apply]
      exact Finset.sum_eq_zero fun p hp => by simp [Finsupp.single_apply, (hmem p hp).1]
    have hdif : ∀ p ∈ chPairs blk pos s, splitAt z (dif p) = Polynomial.C (dif p) := by
      intro p hp
      rw [dif, map_sub, map_sub, splitAt_ne (hmem p hp).1, splitAt_ne (hmem p hp).2]
    have hD : splitAt z (∏ p ∈ chPairs blk pos s, dif p) = Polynomial.C (∏ p ∈ chPairs blk pos s, dif p) := by
      rw [map_prod, map_prod]
      exact Finset.prod_congr rfl hdif
    have hG : splitAt z (coProd (chPairs blk pos s) dif) = Polynomial.C (coProd (chPairs blk pos s) dif) := by
      simp only [coProd, map_prod, map_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun q hq => hdif q (Finset.mem_of_mem_erase hq)
    have hdif' : ∀ b ∈ P, splitAt z (dif (g b)) = Polynomial.X - Polynomial.C (X b) := by
      intro b hb
      have : b ≠ z := fun h => hz (h ▸ (Finset.mem_filter.1 hb).1)
      change splitAt z (X z - X b) = _
      rw [map_sub, splitAt_self, splitAt_ne this]
    have hM : splitAt z (∏ p ∈ P.map g, dif p) = ∏ b ∈ P, (Polynomial.X - Polynomial.C (X b)) := by
      rw [Finset.prod_map, map_prod]
      exact Finset.prod_congr rfl hdif'
    have hGP : splitAt z (coProd (P.map g) dif) = coProd P fun b => (Polynomial.X - Polynomial.C (X b)) := by
      rw [coProd_map]
      simp only [coProd, map_prod, map_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun q hq => hdif' q (Finset.mem_of_mem_erase hq)
    constructor
    · rw [hE, coeff_splitAt _ _ _ hE0, hW, Finset.prod_union hdisj, map_mul, hD, hM, Polynomial.coeff_C_mul,
        coeff_prod_card, mul_one, ih1]
    · intro c
      have hL : splitAt z (∑ x ∈ s, C (c (blk x)) * X x) = Polynomial.C (∑ x ∈ s, C (c (blk x)) * X x) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have : x ≠ z := fun h => hz (h ▸ hx)
        rw [map_mul, map_mul, splitAt_C, splitAt_ne this]
      rw [hE, coeff_splitAt _ _ _ hE0, hW, coProd_union hdisj, Finset.sum_insert hz, Finset.sum_insert hz, map_mul,
        map_add, map_add, map_mul, map_mul, map_mul, hD, hM, hG, hGP, hL, splitAt_C, splitAt_self, add_mul,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, coeff_prod_card, coeff_coProd_card, mul_one, mul_zero, add_zero, coeff_add, ih2,
        mul_assoc, Polynomial.coeff_C_mul, coeff_C_mul, Finset.image_insert]
      rcases P.eq_empty_or_nonempty with h0 | h0
      · have hn : blk z ∉ s.image blk := by
          intro h
          obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 h
          have : x ∈ P := Finset.mem_filter.2 ⟨hx, hx'⟩
          simp [h0] at this
        rw [Finset.sum_insert hn, h0]
        simp
      · have hn : blk z ∈ s.image blk := by
          obtain ⟨x, hx⟩ := h0
          exact Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
        have hpos : 0 < P.card := h0.card_pos
        have h3 := ih2 fun b => if b = blk z then 1 else 0
        have h4 : (∑ x ∈ s, C (if blk x = blk z then (1 : ℝ) else 0) * X x : MvPolynomial σ ℝ) = ∑ x ∈ P, X x := by
          rw [hP, Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [h4, Finset.sum_boole, Finset.sum_ite_eq', if_pos hn, ← hP] at h3
        have h5 : ∀ F : Polynomial (MvPolynomial σ ℝ), (Polynomial.X * F).coeff P.card = F.coeff (P.card - 1) := by
          intro F
          rw [← Polynomial.coeff_X_mul F, Nat.sub_add_cancel hpos]
        rw [Finset.insert_eq_of_mem hn, h5,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.prod_X_sub_C_coeff_card_pred _ _ hpos, coeff_coProd_pred, coeff_add, mul_neg, coeff_neg,
          mul_comm (coProd _ _), h3, mul_comm _ (P.card : MvPolynomial σ ℝ), ← map_natCast C, coeff_C_mul, ih1]
        ring
end GlobalTheory.FlagCurveCore
