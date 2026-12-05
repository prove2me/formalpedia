-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Induction.T_K_prime_succ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:49.532414+00:00
-- url     : https://prove2.me/submissions/507f578a-1129-409f-adaa-8fa1f2e756b5

import Mathlib
import Definitions.hex_a4.hex_75.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy2
import Definitions.hex_02.hex_9e.Def_WeilConjectures_ArtinApprox_FormalOrderSubstitution
import Theorems.hex_b0.hex_8e.Thm_WeilConjectures_ArtinApprox_Lemma512_lemma512
import Theorems.hex_13.hex_63.Thm_WeilConjectures_ArtinApprox_Tougeron_tougeron_subalgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Induction.T_K_prime_succ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Induction

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

attribute [local instance] WeilConjectures.ArtinApprox.ChainRule.isDomain_mvPowerSeries

/-- The induction step of Artin approximation -/
theorem _root_.solution {n : ℕ} (hT : T_K K n) : T_K' K (n + 1) := by
  intro R _ hX hmax m r f ŷ hf c
  classical

  obtain ⟨h, F, e, q, hF, -, hδ, hq, hqI⟩ :=
    ChainRule.exists_jacobian_data (K := K) (σ := Fin (n + 1)) (τ := Fin m) ŷ
  set δ := (Matrix.of fun i k ↦ MvPolynomial.pderiv (Sum.inr (e k)) (F i)).det with hδdef
  set ev := MvPolynomial.aeval (R := K) (Sum.elim MvPowerSeries.X ŷ) with hev
  set d := (ev δ).order.toNat with hd
  have hdord : (ev δ).order = d := (MvPowerSeries.ne_zero_iff_order_finite.1 hδ).symm
  set dq := (ev q).order.toNat with hdq
  have hqord : (ev q).order = dq := (MvPowerSeries.ne_zero_iff_order_finite.1 hq).symm
  set c₁ := max c (dq + 1) with hc₁
  have hcc₁ : c ≤ c₁ := le_max_left _ _
  have hdqc₁ : dq < c₁ := lt_of_lt_of_le (Nat.lt_succ_self dq) (le_max_right _ _)
  have hc₁0 : c₁ ≠ 0 := by omega
  set c' := c₁ + 2 * d with hc'
  have hc₁c' : c₁ ≤ c' := Nat.le_add_right _ _

  obtain ⟨yt, hyt, hytc⟩ := Lemma512.lemma512 hT R hX hmax (δ ^ 2) F ŷ
    (by rw [map_pow]; exact pow_ne_zero 2 hδ) (fun i ↦ by rw [hF i]; exact dvd_zero _) c'
  set Y : Fin m → MvPowerSeries (Fin (n + 1)) K := fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)
    with hY
  have hYc : ∀ j, Y j - ŷ j ∈ spanX (Fin (n + 1)) K ^ c' := hytc

  have hδY : (MvPolynomial.aeval (Sum.elim MvPowerSeries.X Y) δ).order = d := by
    rw [order_eq_of_sub_mem_spanX_pow (aeval_sumElim_sub_mem_spanX_pow δ hYc), ← hev, hdord]
    rw [← hev, hdord]
    exact_mod_cast (show d < c' by omega)
  have htoug : ∀ i, ∃ e' : R, (e' : MvPowerSeries (Fin (n + 1)) K) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K)) ^ c₁ ∧
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X Y) (F i) =
        MvPolynomial.aeval (Sum.elim MvPowerSeries.X Y) δ ^ 2 * e' := by
    intro i
    obtain ⟨hi, hhi⟩ := hyt i
    rw [map_pow] at hhi
    refine ⟨hi, ?_, hhi⟩
    have hFi : MvPolynomial.aeval (Sum.elim MvPowerSeries.X Y) (F i) ∈
        spanX (Fin (n + 1)) K ^ c' := aeval_sumElim_mem_spanX_pow_of_eq_zero (F i) (hF i) hYc
    rw [mem_spanX_pow_iff_le_order, hhi, MvPowerSeries.order_mul, pow_two,
      MvPowerSeries.order_mul, hδY] at hFi
    rw [mem_spanX_pow_iff_le_order]
    have h2 : ((2 * d : ℕ) : ℕ∞) + (c₁ : ℕ∞) ≤ ((2 * d : ℕ) : ℕ∞) +
        (hi : MvPowerSeries (Fin (n + 1)) K).order := by
      calc ((2 * d : ℕ) : ℕ∞) + (c₁ : ℕ∞) = (c' : ℕ∞) := by rw [hc']; push_cast; ring
        _ ≤ (d : ℕ∞) + d + (hi : MvPowerSeries (Fin (n + 1)) K).order := hFi
        _ = _ := by push_cast; ring
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 h2

  obtain ⟨y, hy0, hyy, -⟩ := Tougeron.tougeron_subalgebra R hX hmax F e c₁ hc₁0 yt htoug
  have hyŷ : ∀ j, (y j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈ spanX (Fin (n + 1)) K ^ c₁ := by
    intro j
    obtain ⟨e', he', hye⟩ := hyy j
    have : (y j : MvPowerSeries (Fin (n + 1)) K) - ŷ j =
        ((y j : MvPowerSeries (Fin (n + 1)) K) - Y j) + (Y j - ŷ j) := by ring
    rw [this]
    refine Ideal.add_mem _ ?_ (Ideal.pow_le_pow_right hc₁c' (hYc j))
    rw [hye]
    exact Ideal.mul_mem_left _ _ he'

  have hqy : MvPolynomial.aeval (Sum.elim MvPowerSeries.X fun j ↦
      (y j : MvPowerSeries (Fin (n + 1)) K)) q ≠ 0 :=
    aeval_sumElim_ne_zero_of_sub_mem_spanX_pow q (by rw [← hev, hqord]; exact_mod_cast hdqc₁) hyŷ
  refine ⟨y, fun i ↦ ?_, fun j ↦ Ideal.pow_le_pow_right hcc₁ (hyŷ j)⟩
  exact ChainRule.aeval_eq_zero_of_mul_mem_span F q (f i) (hqI _ (hf i)) _ hy0 hqy

end WeilConjectures.ArtinApprox.Induction
end

end
