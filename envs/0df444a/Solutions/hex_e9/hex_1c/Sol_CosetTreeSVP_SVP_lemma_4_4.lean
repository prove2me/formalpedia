-- Prove2me | solution 1 for CosetTreeSVP.SVP.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:41:39.107524+00:00
-- url     : https://prove2.me/submissions/0d3b0936-1a65-49f7-ad1b-ba7b58faf3d0

import Mathlib
import Definitions.hex_dc.hex_12.Def_CosetTreeSVP_SVP_Basics
import Definitions.hex_15.hex_51.Def_CosetTreeSVP_SVP_Tree

section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace CosetTreeSVP.SVP.Dev.L44
open CosetTreeSVP.SVP

lemma omegaPow_eq (q : ℕ) [NeZero q] (z : ZMod q) : omegaPow q z = ZMod.stdAddChar z := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; rfl

lemma dotq_add {n q : ℕ} (u d e : Fin n → ZMod q) : dotq u (d + e) = dotq u d + dotq u e := by
  simp [dotq, mul_add, Finset.sum_add_distrib]

lemma dotq_single {n q : ℕ} (u : Fin n → ZMod q) (k : Fin n) (x : ZMod q) :
    dotq u (Pi.single k x) = u k * x := by
  simp [dotq, Pi.single_apply]

lemma dotq_sub {n q : ℕ} (a b d : Fin n → ZMod q) : dotq a d - dotq b d = dotq (a - b) d := by
  simp [dotq, sub_mul, Finset.sum_sub_distrib]

lemma orth {n m q j : ℕ} [NeZero q] (hq : q.Prime) (a a' : Hsub n m q j) :
    ∑ d : Hsub n m q j, ZMod.stdAddChar (dotq a.val d.val - dotq a'.val d.val) =
      if a = a' then (Fintype.card (Hsub n m q j) : ℂ) else 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  by_cases h : a = a'
  · subst h; simp
  rw [if_neg h]
  have : ∃ k, a.val k - a'.val k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Subtype.ext (funext fun k => sub_eq_zero.mp (hc k)))
  obtain ⟨k, hk⟩ := this
  have hblk : blk n m k = j := by
    by_contra hb
    exact hk (by rw [a.2 k hb, a'.2 k hb]; simp)
  have hprim := ZMod.isPrimitive_stdAddChar q
  obtain ⟨x, hx⟩ : ∃ x : ZMod q, ZMod.stdAddChar ((a.val k - a'.val k) * x) ≠ 1 := by
    by_contra hc; push Not at hc
    have := hprim hk
    apply this
    ext x; simpa [mul_comm] using hc x
  let e : Hsub n m q j := ⟨Pi.single k x, fun l hl => by
    have : l ≠ k := fun h => hl (h ▸ hblk)
    simp [Pi.single_apply, this]⟩
  let σ : Hsub n m q j ≃ Hsub n m q j :=
    { toFun := fun d => ⟨d.val + e.val, fun l hl => by simp [d.2 l hl, e.2 l hl]⟩
      invFun := fun d => ⟨d.val - e.val, fun l hl => by simp [d.2 l hl, e.2 l hl]⟩
      left_inv := fun d => by ext; simp
      right_inv := fun d => by ext; simp }
  set S := ∑ d : Hsub n m q j, ZMod.stdAddChar (dotq a.val d.val - dotq a'.val d.val)
  have hS : S = ZMod.stdAddChar ((a.val k - a'.val k) * x) * S := by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp σ _).symm.trans ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    show _ = _
    simp only [σ, Equiv.coe_fn_mk, e, dotq_sub, dotq_add, dotq_single]
    rw [← dotq_sub]
    ring
  have : (1 - ZMod.stdAddChar ((a.val k - a'.val k) * x)) * S = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hx
  · exact h1


lemma sum_w {n p m q : ℕ} [NeZero q] (hq : q.Prime) (α α' : Fam n p m q) :
    ∑ δ : Fam n p m q,
      (starRingEnd ℂ (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) *
        ∏ ia : TIdx p m, omegaPow q (-(dotq (α' ia).val (δ ia).val))) =
      if α = α' then (Fintype.card (Fam n p m q) : ℂ) else 0 := by
  classical
  have h1 : ∀ δ : Fam n p m q,
      starRingEnd ℂ (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) *
        ∏ ia : TIdx p m, omegaPow q (-(dotq (α' ia).val (δ ia).val)) =
      ∏ ia : TIdx p m, ZMod.stdAddChar (dotq (α ia).val (δ ia).val - dotq (α' ia).val (δ ia).val) := by
    intro δ
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ia _ => ?_
    rw [omegaPow_eq, omegaPow_eq, ← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [h1]
  have hp := Finset.prod_univ_sum (ι := TIdx p m) (κ := fun ia => Hsub n m q (ia.1.val + 1))
    (fun ia => (Finset.univ : Finset (Hsub n m q (ia.1.val + 1))))
    (fun ia d => ZMod.stdAddChar (dotq (α ia).val d.val - dotq (α' ia).val d.val))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  simp_rw [orth hq]
  rw [Finset.prod_ite_zero, Fintype.card_pi]
  push_cast
  simp [funext_iff]

theorem main {n p m q : ℕ} [NeZero q] (hq : q.Prime) (Bα : Fam n p m q → CE n) :
    ∑ δ : Fam n p m q, (Fintype.card (Fam n p m q) : ℝ)⁻¹ *
        ‖∑ α : Fam n p m q,
          (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) • Bα α‖ ^ 2 =
      ∑ α : Fam n p m q, ‖Bα α‖ ^ 2 := by
  classical
  have hcard : (Fintype.card (Fam n p m q) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Fam n p m q) := Fintype.card_pos
    exact_mod_cast this.ne'
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ x : CE n, ((‖x‖ : ℝ) : ℂ) ^ 2 = inner ℂ x x := fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  simp_rw [key]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ α : Fam n p m q, ∑ δ : Fam n p m q, ∑ α' : Fam n p m q,
      (Fintype.card (Fam n p m q) : ℂ)⁻¹ *
        (starRingEnd ℂ (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) *
          ((∏ ia : TIdx p m, omegaPow q (-(dotq (α' ia).val (δ ia).val))) * inner ℂ (Bα α) (Bα α'))) =
      inner ℂ (Bα α) (Bα α) := by
    intro α
    rw [Finset.sum_comm]
    have : ∀ α' : Fam n p m q, ∑ δ : Fam n p m q,
      (Fintype.card (Fam n p m q) : ℂ)⁻¹ *
        (starRingEnd ℂ (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) *
          ((∏ ia : TIdx p m, omegaPow q (-(dotq (α' ia).val (δ ia).val))) * inner ℂ (Bα α) (Bα α'))) =
      if α = α' then inner ℂ (Bα α) (Bα α') else 0 := by
      intro α'
      have e := sum_w hq α α'
      calc _ = (Fintype.card (Fam n p m q) : ℂ)⁻¹ * inner ℂ (Bα α) (Bα α') *
            ∑ δ : Fam n p m q,
              (starRingEnd ℂ (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) *
                ∏ ia : TIdx p m, omegaPow q (-(dotq (α' ia).val (δ ia).val))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ => ?_; ring
        _ = _ := by
            rw [e]; split_ifs with h
            · subst h; field_simp
            · simp
    simp_rw [this]
    simp
  have h2 := Finset.sum_congr rfl fun α (_ : α ∈ Finset.univ) => this α
  exact h2

end CosetTreeSVP.SVP.Dev.L44

namespace CosetTreeSVP.SVP

theorem chk_lemma_4_4 (n p m q : ℕ) [NeZero q] (hq : q.Prime) (Bα : Fam n p m q → CE n) :
    ∑ δ : Fam n p m q, (Fintype.card (Fam n p m q) : ℝ)⁻¹ *
        ‖∑ α : Fam n p m q,
          (∏ ia : TIdx p m, omegaPow q (-(dotq (α ia).val (δ ia).val))) • Bα α‖ ^ 2 =
      ∑ α : Fam n p m q, ‖Bα α‖ ^ 2 := Dev.L44.main hq Bα

end CosetTreeSVP.SVP
end

theorem solution : type_of% @CosetTreeSVP.SVP.chk_lemma_4_4 := @CosetTreeSVP.SVP.chk_lemma_4_4
