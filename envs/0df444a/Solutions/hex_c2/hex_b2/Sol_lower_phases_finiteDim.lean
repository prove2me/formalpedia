-- Prove2me | solution 1 for lower_phases_finiteDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:44.183609+00:00
-- url     : https://prove2.me/submissions/0ae02a8f-d564-4277-9ee6-b8dcfdf31967

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e0.hex_8f.Thm_kyFan_ne_top
public import Theorems.hex_5e.hex_29.Thm_lipschitzWith_kyFan_toReal
public import Theorems.hex_ea.hex_ff.Thm_finrank_obSpan
public import Theorems.hex_5e.hex_61.Thm_inner_eq_zero_of_mem_obSpan
public import Theorems.hex_72.hex_b4.Thm_monotoneOn_of_rderiv_nonneg
public import Theorems.hex_29.hex_47.Thm_exists_phaseLift
public import Theorems.hex_92.hex_24.Thm_IsPhaseLift_sum_le_integral
public import Theorems.hex_8f.hex_a4.Thm_im_inner_apply_eq_sum

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) (hAc : ContinuousOn A (Icc 0 b))
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (Y : Submodule ℂ F) (hY : ∀ y ∈ Y, y ≠ 0 → (⟪y, V b y⟫_ℂ).im < 0)
    {p : ℕ} (hp : p ≤ finrank ℂ Y) :
    ENNReal.ofReal (Real.pi * p) ≤ ∫⁻ t in Icc 0 b, kyFan p (A t) := by
  classical
  set n := finrank ℂ F with hn
  obtain ⟨lam, hl⟩ := exists_phaseLift (n := n) rfl hb hVu hV0 hVc hVd hAs
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn.symm)⟩
  have hmono : ∀ k, MonotoneOn (lam k) (Icc 0 b) := by
    choose! u hu using hl.2.2.2
    exact fun k => monotoneOn_of_rderiv_nonneg (hl.2.1 k) (fun t ht => hu t ht k)
      (fun t ht => hApos t (Ico_subset_Icc_self ht) _)
  have hnn : ∀ k, 0 ≤ lam k b := fun k => by
    have := hmono k ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
    rwa [hl.1 k] at this
  obtain ⟨e, he⟩ := hl.2.2.1 b ⟨hb, le_rfl⟩
  set J := Finset.univ.filter fun k => Real.sin (lam k b) < 0 with hJ
  -- at least `dim Y` branches end in the lower semicircle
  have hJcard : finrank ℂ Y ≤ J.card := by
    by_contra hcon
    push_neg at hcon
    set W := obSpan e Jᶜ with hW
    have hWr : finrank ℂ W = n - J.card := by
      rw [hW, finrank_obSpan, Finset.card_compl, Fintype.card_fin]
    have hJn : J.card ≤ n := by
      simpa using Finset.card_le_univ J
    have hnd : ¬ Disjoint Y W := by
      intro hd
      have := Submodule.finrank_add_finrank_le_of_disjoint hd
      omega
    rw [Submodule.disjoint_def] at hnd
    push_neg at hnd
    obtain ⟨y, hyY, hyW, hy0⟩ := hnd
    have h1 := hY y hyY hy0
    rw [im_inner_apply_eq_sum e (V b) (fun k => lam k b) he y] at h1
    have h2 : 0 ≤ ∑ k, Real.sin (lam k b) * ‖⟪e k, y⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_nonneg fun k _ => ?_
      by_cases hk : k ∈ J
      · rw [inner_eq_zero_of_mem_obSpan e Jᶜ hyW (by simpa using hk)]
        simp
      · have : 0 ≤ Real.sin (lam k b) := by
          simpa [hJ] using hk
        positivity
    linarith
  obtain ⟨J', hJ'J, hJ'⟩ := Finset.exists_subset_card_eq (hp.trans hJcard)
  -- each such branch has travelled more than `π`
  have hpi : ∀ k ∈ J, Real.pi ≤ lam k b := by
    intro k hk
    by_contra hcon
    push_neg at hcon
    have := Real.sin_nonneg_of_nonneg_of_le_pi (hnn k) hcon.le
    have hk' := (Finset.mem_filter.1 hk).2
    linarith
  have hcost : Real.pi * p ≤ ∫ t in (0 : ℝ)..b, (kyFan J'.card (A t)).toReal := by
    calc Real.pi * p = ∑ _k ∈ J', Real.pi := by simp [hJ', mul_comm]
      _ ≤ ∑ k ∈ J', lam k b := Finset.sum_le_sum fun k hk => hpi k (hJ'J hk)
      _ ≤ _ := hl.sum_le_integral rfl hb hApos hAc J'
  have hgc : ContinuousOn (fun t => (kyFan J'.card (A t)).toReal) (Icc 0 b) :=
    (lipschitzWith_kyFan_toReal _).continuous.comp_continuousOn hAc
  have hint : ENNReal.ofReal (∫ t in (0 : ℝ)..b, (kyFan J'.card (A t)).toReal) =
      ∫⁻ t in Icc 0 b, kyFan J'.card (A t) := by
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hgc.integrableOn_Icc
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun t => ENNReal.ofReal_toReal (kyFan_ne_top _ _)
  rw [← hJ']
  calc ENNReal.ofReal (Real.pi * J'.card) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..b,
        (kyFan J'.card (A t)).toReal) := ENNReal.ofReal_le_ofReal (hJ' ▸ hcost)
    _ = ∫⁻ t in Icc 0 b, kyFan J'.card (A t) := hint
