-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embeddedDisk_charField_add_of_reeb_notMem_range
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:29:14.20947+00:00
-- url     : https://prove2.me/submissions/0785cbb2-9f49-4699-91c8-f3cc0a62b6ba
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.hex_b3.hex_9d.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.hex_89.hex_c5.Thm_FiniteEnergyPlane_omega0_ds_dt_eq_of_charField_eq_add
import Theorems.hex_af.hex_30.Thm_FlowCalculus_eq_of_apply_eq_flow_apply
import Theorems.hex_4b.hex_6e.Thm_FlowCalculus_fderiv_comp_time_space_apply



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-! Reduction of `exists_embeddedDisk_charField_add_of_reeb_notMem_range` to the Reeb flow
`exists_reebFlow`, the density identity `omega0_ds_dt_eq_of_charField_eq_add`, and flow-box
injectivity `FlowCalculus.eq_of_apply_eq_flow_apply`, and the chain rule
`FlowCalculus.fderiv_comp_time_space_apply`. -/

theorem LRP_liouville_add_smul {n : ℕ} (x u v : V n) (a : ℝ) :
    liouville x (a • u + v) = a * liouville x u + liouville x v := by
  unfold liouville omega0 dot
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_div, mul_div_assoc, mul_left_comm]
  rw [← Finset.mul_sum]; ring

theorem exists_embeddedDisk_charField_add_of_reeb_notMem_range_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ ρ' : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hρ' : 1 < ρ') (hρρ' : ρ' < ρ) (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ')
    (hKR : ∀ z ∈ K, reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' ρ' ∧ (∀ z ∉ K, e' z = e z) ∧
        (∀ z, h z = 0 → e' z = e z) ∧
        (∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) ∧
        (∀ z, omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z)) ∧
        ∀ z ∈ K, reeb H (e' z) ∉ Set.range (fderiv ℝ e' z) := by
  obtain ⟨hecd, -, heS, heinj, heD⟩ := he
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦinj, hΦH, hΦS⟩ := exists_reebFlow H hH
  have hΦd : ∀ p : ℝ × V 1, DifferentiableAt ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) p :=
    fun p => (hΦ.differentiable (by simp)).differentiableAt
  have hed : Differentiable ℝ e := hecd.differentiable (by simp)
  have hΦ0' : Φ 0 = id := funext hΦ0
  have hLsub : closedBall (0 : ℂ) ρ' ⊆ ball 0 ρ := closedBall_subset_ball hρρ'
  have hKb : ∀ z ∈ K, z ∈ ball (0 : ℂ) ρ := fun z hz => hLsub (ball_subset_closedBall (hKρ hz))
  -- the derivative of `H ∘ e` vanishes on the disk
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heS hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  -- transversality on `K` in the form used below
  have htr : ∀ z ∈ K, ∀ (τ : ℝ) (w : ℂ), τ • reeb H (e z) + fderiv ℝ e z w = 0 → τ = 0 ∧ w = 0 := by
    intro z hz τ w hτ
    by_cases hτ0 : τ = 0
    · subst hτ0
      refine ⟨rfl, heD z (hKb z hz) ?_⟩
      simpa using hτ
    · exfalso
      apply hKR z hz
      refine ⟨-τ⁻¹ • w, ?_⟩
      rw [map_smul, show fderiv ℝ e z w = -(τ • reeb H (e z)) from eq_neg_of_add_eq_zero_right hτ]
      rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hτ0, one_smul]
  -- flow-box injectivity
  obtain ⟨δ, hδ, hδinj⟩ := FlowCalculus.eq_of_apply_eq_flow_apply Φ (hΦ.of_le (by simp)) hΦ0 e
    (hecd.of_le (by simp)) K (closedBall 0 ρ') hK (isCompact_closedBall 0 ρ')
    (fun z hz => ball_subset_closedBall (hKρ hz)) (heinj.mono hLsub) (by
      intro z hz a b hab
      have key : ∀ q : ℝ × ℂ, fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z) q =
          q.1 • reeb H (e z) + fderiv ℝ e z q.2 := by
        intro q
        have := FlowCalculus.fderiv_comp_time_space_apply Φ (fun p : ℝ × ℂ => p.1) (fun p : ℝ × ℂ => e p.2) (0, z)
          (hΦd _) differentiableAt_fst ((hed z).comp _ differentiableAt_snd) q
        dsimp only at this
        have hs : fderiv ℝ (fun p : ℝ × ℂ => e p.2) (0, z) =
            (fderiv ℝ e z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
          ((hed z).hasFDerivAt.comp ((0 : ℝ), z) hasFDerivAt_snd).fderiv
        rw [this, ((hΦS 0 (e z) (heS (hKb z hz))).1).deriv, hΦ0]
        rw [hΦ0', fderiv_id, hs, fderiv_fst]
        rfl
      have hsub : (a.1 - b.1) • reeb H (e z) + fderiv ℝ e z (a.2 - b.2) = 0 := by
        have := congrArg (fun q => q) hab
        rw [key, key] at this
        rw [map_sub, sub_smul]
        rw [← sub_eq_zero] at this
        rw [← this]; abel
      obtain ⟨h1, h2⟩ := htr z hz _ _ hsub
      exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2))
  refine ⟨δ / 2, by positivity, ?_⟩
  intro h hh hhK hhε
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  set e' : ℂ → V 1 := fun z => Φ (h z) (e z) with he'_def
  have he'cd : ContDiff ℝ ∞ e' := hΦ.comp (hh.prodMk hecd)
  have hzero : ∀ z, h z = 0 → e' z = e z := by
    intro z hz; simp [he'_def, hz, hΦ0]
  have hoffK : ∀ z ∉ K, h z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h' => hz (hhK h'))
  -- off `K` everything is locally unchanged
  have hoff : ∀ z ∉ K, fderiv ℝ e' z = fderiv ℝ e z ∧ fderiv ℝ h z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport h := fun h' => hz (hhK h')
    have hev : h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz'
    refine ⟨?_, by rw [hev.fderiv_eq]; simp⟩
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hev] with y hy using hzero y hy
  -- the derivative of `e'` on the disk
  have hform : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ e' z w =
      fderiv ℝ (Φ (h z)) (e z) (fderiv ℝ h z w • reeb H (e z) + fderiv ℝ e z w) := by
    intro z hz w
    have := FlowCalculus.fderiv_comp_time_space_apply Φ h e z (hΦd _) (hhd z) (hed z) w
    rw [this, ((hΦS (h z) (e z) (heS hz)).1).deriv, map_add, map_smul,
      ((hΦS (h z) (e z) (heS hz)).2.1)]
  have hchar : ∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ) := by
    intro z
    by_cases hzK : z ∈ K
    · have hzρ := hKb z hzK
      have hxS := heS hzρ
      have hinv := (hΦS (h z) (e z) hxS).2.2
      have hR1 : liouville (e' z) (reeb H (e' z)) = 1 :=
        (reeb_spec H hH _ (by show H (Φ _ _) = 1; rw [hΦH]; exact hxS)).2.1
      have hc : ∀ w, liouville (e' z) (fderiv ℝ e' z w) =
          fderiv ℝ h z w + liouville (e z) (fderiv ℝ e z w) := by
        intro w
        rw [hform z hzρ w, map_add, map_smul, (hΦS (h z) (e z) hxS).2.1, LRP_liouville_add_smul,
          hinv _ (hdH z hzρ w)]
        rw [show Φ (h z) (e z) = e' z from rfl, hR1, mul_one]
      simp only [charField, ds, dt, hc]
      apply Complex.ext <;> simp <;> ring
    · have h1 := (hoff z hzK).1
      have h2 := (hoff z hzK).2
      have h3 := hzero z (hoffK z hzK)
      simp only [charField, ds, dt, h1, h2, h3]
      apply Complex.ext <;> simp
  refine ⟨e', ⟨he'cd, hρ', fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ h12 => ?_, fun z hz => ?_⟩,
    fun z hz => hzero z (hoffK z hz), hzero, hchar, fun z => ?_, fun z hz => ?_⟩
  · -- maps into `S`
    have hzρ := hLsub (ball_subset_closedBall hz)
    show H (Φ (h z) (e z)) = 1
    rw [hΦH]; exact heS hzρ
  · -- injective
    have hb1 := ball_subset_closedBall hz₁
    have hb2 := ball_subset_closedBall hz₂
    have key : ∀ a b, e' a = e' b → e a = Φ (h b - h a) (e b) := by
      intro a b hab
      have := congrArg (Φ (-h a)) hab
      simp only [he'_def, hΦadd] at this
      rwa [neg_add_cancel, hΦ0, show -h a + h b = h b - h a by ring] at this
    have hlt : ∀ a b, |h b - h a| < δ := fun a b => by
      have := abs_sub (h b) (h a); have := hhε a; have := hhε b; linarith
    by_cases hK2 : z₂ ∈ K
    · exact hδinj z₁ hb1 z₂ hK2 _ (hlt _ _) (key _ _ h12)
    by_cases hK1 : z₁ ∈ K
    · exact (hδinj z₂ hb2 z₁ hK1 _ (hlt _ _) (key _ _ h12.symm)).symm
    · have h12' := h12
      rw [hzero _ (hoffK _ hK1), hzero _ (hoffK _ hK2)] at h12'
      exact heinj (hLsub hb1) (hLsub hb2) h12'
  · -- immersion
    have hzρ := hLsub (ball_subset_closedBall hz)
    intro a b hab
    by_cases hzK : z ∈ K
    · have h0 : fderiv ℝ e' z (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rw [hform z hzρ] at h0
      have h0' := hΦinj (h z) (e z) (h0.trans (map_zero _).symm)
      obtain ⟨-, h2⟩ := htr z hzK _ _ h0'
      exact sub_eq_zero.1 h2
    · rw [(hoff z hzK).1] at hab
      exact heD z hzρ hab
  · -- density
    exact omega0_ds_dt_eq_of_charField_eq_add e e' h (hecd.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
      (he'cd.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (hh.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hchar z
  · -- transversality
    rintro ⟨w, hw⟩
    have hzρ := hKb z hz
    have hxS := heS hzρ
    have hw' : fderiv ℝ (Φ (h z)) (e z) (fderiv ℝ h z w • reeb H (e z) + fderiv ℝ e z w) =
        fderiv ℝ (Φ (h z)) (e z) (reeb H (e z)) := by
      rw [← hform z hzρ, (hΦS (h z) (e z) hxS).2.1]; exact hw
    have h1 := hΦinj (h z) (e z) hw'
    have hDe : fderiv ℝ e z w = (1 - fderiv ℝ h z w) • reeb H (e z) := by
      rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' h1
    apply hKR z hz
    by_cases hc : 1 - fderiv ℝ h z w = 0
    · exfalso
      rw [hc, zero_smul] at hDe
      have hw0 : w = 0 := heD z hzρ (hDe.trans (map_zero _).symm)
      rw [hw0, map_zero] at hc; norm_num at hc
    · refine ⟨(1 - fderiv ℝ h z w)⁻¹ • w, ?_⟩
      rw [map_smul, hDe, smul_smul, inv_mul_cancel₀ hc, one_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ ρ' : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hρ' : 1 < ρ') (hρρ' : ρ' < ρ) (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ')
    (hKR : ∀ z ∈ K, reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' ρ' ∧ (∀ z ∉ K, e' z = e z) ∧
        (∀ z, h z = 0 → e' z = e z) ∧
        (∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) ∧
        (∀ z, omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z)) ∧
        ∀ z ∈ K, reeb H (e' z) ∉ Set.range (fderiv ℝ e' z) :=
  exists_embeddedDisk_charField_add_of_reeb_notMem_range_aux H hH e ρ ρ' he hρ' hρρ' K hK hKρ hKR
