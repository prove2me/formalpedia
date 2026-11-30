-- Prove2me | solution 1 for crossings_of_arc_finiteDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:46.628425+00:00
-- url     : https://prove2.me/submissions/1293ebe3-719f-4095-8419-f793094776e8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_72.hex_b4.Thm_monotoneOn_of_rderiv_nonneg
public import Theorems.hex_29.hex_47.Thm_exists_phaseLift
public import Theorems.hex_39.hex_d3.Thm_crossingMult_eq_card
public import Theorems.hex_97.hex_ce.Thm_finrank_le_card_of_approx_eigen
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F}
    {b a b₁ α q γ w ρ : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t))
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (ha : 0 ≤ a) (hab : a < b₁) (hb₁ : b₁ ≤ b)
    (hαγ : α < γ - w) (hγq : γ + w ≤ q) (hw0 : 0 ≤ w)
    (hgap : ∀ θ ∈ Icc α q, ∀ y, y ≠ 0 → (V a - exp (θ * I) • 1) y ≠ 0)
    (Y : Submodule ℂ F) (hY : ∀ y ∈ Y, ‖(V b₁ - exp (γ * I) • 1) y‖ ≤ ρ * ‖y‖)
    (hρ : ρ ^ 2 < 2 - 2 * Real.cos w) :
    ∃ S : Finset ℝ, ↑S ⊆ Ioo a b₁ ∧ (finrank ℂ Y : ℕ∞) ≤ ∑ t ∈ S, crossingMult V α t := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨lam, hl⟩ := exists_phaseLift hn hb hVu hV0 hVc hVd hAs
  obtain ⟨-, hlc, hle, hld⟩ := hl
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn)⟩
  choose! u hu using hld
  have hmono : ∀ k, MonotoneOn (lam k) (Icc 0 b) := fun k =>
    monotoneOn_of_rderiv_nonneg (hlc k) (fun t ht => hu t ht k)
      (fun t ht => hApos t (Ico_subset_Icc_self ht) _)
  have hb₁I : b₁ ∈ Icc 0 b := ⟨ha.trans hab.le, hb₁⟩
  have haI : a ∈ Icc 0 b := ⟨ha, hab.le.trans hb₁⟩
  obtain ⟨e, he⟩ := hle b₁ hb₁I
  have hcard := finrank_le_card_of_approx_eigen hn e (V b₁) (fun k => exp (lam k b₁ * I)) he
    (exp (γ * I)) Y hY
  set K := Finset.univ.filter fun k => ‖exp (lam k b₁ * I) - exp (γ * I)‖ ≤ ρ with hK
  have hcross : ∀ k ∈ K, ∃ t ∈ Ioo a b₁, exp (lam k t * I) = exp (α * I) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    set d := lam k b₁ - γ with hd
    set j : ℤ := ⌊(d + Real.pi) / (2 * Real.pi)⌋ with hj
    have hj1 : (j : ℝ) ≤ (d + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hj2 : (d + Real.pi) / (2 * Real.pi) < j + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at hj1
    rw [div_lt_iff₀ (by positivity)] at hj2
    set d' := d - j * (2 * Real.pi) with hd'
    have hd'1 : -Real.pi ≤ d' := by rw [hd']; linarith
    have hd'2 : d' < Real.pi := by rw [hd']; linarith
    have hcosd : Real.cos d' = Real.cos d := Real.cos_sub_int_mul_two_pi d j
    have hsq := norm_exp_mul_I_sub_sq (lam k b₁) γ
    have hρ0 : ‖exp (lam k b₁ * I) - exp (γ * I)‖ ^ 2 ≤ ρ ^ 2 := by
      have h0 := norm_nonneg (exp (lam k b₁ * I) - exp (γ * I))
      nlinarith [sq_nonneg (ρ - ‖exp (lam k b₁ * I) - exp (γ * I)‖)]
    have hcos_gt : Real.cos w < Real.cos d' := by
      rw [hcosd, hd]; nlinarith
    have hd'w : |d'| < w := by
      by_contra hcon
      push_neg at hcon
      have := Real.cos_le_cos_of_nonneg_of_le_pi hw0 (abs_le.2 ⟨hd'1, hd'2.le⟩) hcon
      rw [Real.cos_abs] at this
      linarith
    have hlb : γ - w + j * (2 * Real.pi) < lam k b₁ := by
      have := (abs_lt.1 hd'w).1; rw [hd', hd] at this; linarith
    have hub : lam k b₁ < γ + w + j * (2 * Real.pi) := by
      have := (abs_lt.1 hd'w).2; rw [hd', hd] at this; linarith
    -- the phase at `a` lies below `α + 2πj`
    have hla : lam k a < α + j * (2 * Real.pi) := by
      by_contra hcon
      push_neg at hcon
      have hle' : lam k a ≤ lam k b₁ := hmono k haI hb₁I hab.le
      obtain ⟨ea, hea⟩ := hle a haI
      set θ' := lam k a - j * (2 * Real.pi) with hθ'
      have hθ'I : θ' ∈ Icc α q := ⟨by rw [hθ']; linarith, by rw [hθ']; linarith⟩
      have hexp : exp (lam k a * I) = exp (θ' * I) := by
        rw [show (lam k a : ℂ) * I = (θ' : ℂ) * I + (j : ℂ) * (2 * Real.pi * I) by
          rw [hθ']; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      refine hgap θ' hθ'I (ea k) (ea.orthonormal.ne_zero k) ?_
      rw [ContinuousLinearMap.sub_apply, hea k, hexp]
      simp
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo hab.le ((hlc k).mono (Icc_subset_Icc ha hb₁))
      ⟨hla, by linarith⟩
    refine ⟨t, ht, ?_⟩
    rw [htv, show ((α + j * (2 * Real.pi) : ℝ) : ℂ) * I = (α : ℂ) * I + (j : ℂ) * (2 * Real.pi * I)
      by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  choose! tk htk htkv using hcross
  refine ⟨K.image tk, fun t ht => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact htk k hk
  have hle2 : (K.card : ℕ∞) ≤ ∑ t ∈ K.image tk, crossingMult V α t := by
    rw [Finset.card_eq_sum_card_image tk K]
    push_cast
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 ht
    have htI : tk k₀ ∈ Icc 0 b := ⟨ha.trans (htk k₀ hk₀).1.le, (htk k₀ hk₀).2.le.trans hb₁⟩
    obtain ⟨et, het⟩ := hle (tk k₀) htI
    rw [crossingMult_eq_card et (fun k => lam k (tk k₀)) het]
    norm_cast
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨hkK, hkt⟩ := Finset.mem_filter.1 hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := htkv k hkK
    rw [hkt] at this
    exact this
  exact le_trans (by exact_mod_cast hcard) hle2
