-- Prove2me | solution 1 for DbarRegularity.norm_superposition_remainder_and_fderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:48:52.425589+00:00
-- url     : https://prove2.me/submissions/aa2531c6-52e8-442a-b9da-5a66179fb325

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib
import Theorems.hex_81.hex_58.Thm_DbarRegularity_norm_sub_le_of_norm_fderiv_le_on_slice



namespace DbarRegularity

open Metric Set Filter Topology ContinuousLinearMap

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_superposition_remainder_and_fderiv_le_aux {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set ℂ) (hU : IsOpen U) (ρ M ε : ℝ) (f f₀ : ℂ × X → Y)
    (hf : ContDiffOn ℝ 3 f (U ×ˢ ball (0 : X) ρ)) (hf₀ : ContDiffOn ℝ 2 f₀ (U ×ˢ ball (0 : X) ρ))
    (hM : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M)
    (hε : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε)
    (a b : ℂ → X) (z : ℂ) (hz : z ∈ U) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hab : ‖a z‖ + ‖b z‖ < ρ) :
    ‖f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * ‖b z‖ ∧
      ‖fderiv ℝ (fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ (fun x => f₀ (w, x)) 0 (b w))
          z‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * (‖b z‖ + ‖fderiv ℝ b z‖) + M * ‖b z‖ * ‖fderiv ℝ a z‖ := by
  letI : NormedAddCommGroup (ℂ × X →L[ℝ] Y) := inferInstance
  letI : NormedSpace ℝ (ℂ × X →L[ℝ] Y) := inferInstance
  letI : NormedAddCommGroup (ℂ × X →L[ℝ] ℂ × X →L[ℝ] Y) := inferInstance
  letI : NormedSpace ℝ (ℂ × X →L[ℝ] ℂ × X →L[ℝ] Y) := inferInstance
  set Ω := U ×ˢ ball (0 : X) ρ with hΩdef
  have hΩ : IsOpen Ω := hU.prod isOpen_ball
  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) hab
  have hz0 : (z, (0 : X)) ∈ Ω := ⟨hz, mem_ball_self hρ⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hz0 0 (by norm_num))
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε _ hz0 0 (by norm_num))
  have hF : ContDiffOn ℝ 2 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hF' : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) Ω := hF.fderiv_of_isOpen hΩ (by norm_num)
  have hF₀ : ContDiffOn ℝ 1 (fderiv ℝ f₀) Ω := hf₀.fderiv_of_isOpen hΩ (by norm_num)
  have dF : ∀ y ∈ Ω, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have dF₀ : ∀ y ∈ Ω, DifferentiableAt ℝ f₀ y := fun y hy =>
    (hf₀.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have dDF : ∀ y ∈ Ω, DifferentiableAt ℝ (fderiv ℝ f) y := fun y hy =>
    (hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have dDDF : ∀ y ∈ Ω, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y := fun y hy =>
    (hF'.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have dDF₀ : ∀ y ∈ Ω, DifferentiableAt ℝ (fderiv ℝ f₀) y := fun y hy =>
    (hF₀.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have b2 : ∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
    intro y hy
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM y hy 2 (by norm_num)
  have b3 : ∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ M := by
    intro y hy
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hM y hy 3 (by norm_num)
  have e1 : ∀ y ∈ Ω, ‖fderiv ℝ f y - fderiv ℝ f₀ y‖ ≤ ε := by
    intro y hy
    have : fderiv ℝ (fun y => f y - f₀ y) y = fderiv ℝ f y - fderiv ℝ f₀ y :=
      ((dF y hy).hasFDerivAt.sub (dF₀ y hy).hasFDerivAt).fderiv
    rw [← this, ← norm_iteratedFDeriv_one]
    exact hε y hy 1 (by norm_num)
  have e2 : ∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f₀) y‖ ≤ ε := by
    intro y hy
    have hev : fderiv ℝ (fun y => f y - f₀ y) =ᶠ[𝓝 y] fun y => fderiv ℝ f y - fderiv ℝ f₀ y := by
      filter_upwards [hΩ.mem_nhds hy] with w hw
      exact ((dF w hw).hasFDerivAt.sub (dF₀ w hw).hasFDerivAt).fderiv
    have : fderiv ℝ (fderiv ℝ (fun y => f y - f₀ y)) y =
        fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f₀) y := by
      rw [hev.fderiv_eq]
      exact ((dDF y hy).hasFDerivAt.sub (dDF₀ y hy).hasFDerivAt).fderiv
    rw [← this, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hε y hy 2 (by norm_num)
  set A := a z with hAdef
  set B := b z with hBdef
  set R := ‖A‖ + ‖B‖ with hRdef
  have hSΩ : ∀ x ∈ closedBall (0 : X) R, x ∈ ball (0 : X) ρ := fun x hx =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx) hab)
  have hA : A ∈ closedBall (0 : X) R := by
    rw [mem_closedBall_zero_iff]; linarith [norm_nonneg B]
  have hAB : A + B ∈ closedBall (0 : X) R := by
    rw [mem_closedBall_zero_iff]; exact norm_add_le A B
  have hR0 : 0 ≤ R := by positivity
  have kF : ∀ x ∈ closedBall (0 : X) R,
      ‖fderiv ℝ f (z, x) - fderiv ℝ f₀ (z, 0)‖ ≤ M * R + ε := by
    intro x hx
    have h1 := norm_sub_le_of_norm_fderiv_le_on_slice U ρ M (fderiv ℝ f) dDF b2 hz
      (mem_ball_self hρ) (hSΩ x hx)
    have h2 := e1 _ hz0
    calc ‖fderiv ℝ f (z, x) - fderiv ℝ f₀ (z, 0)‖ =
          ‖(fderiv ℝ f (z, x) - fderiv ℝ f (z, 0)) + (fderiv ℝ f (z, 0) - fderiv ℝ f₀ (z, 0))‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ M * ‖x - 0‖ + ε := add_le_add h1 h2
      _ ≤ M * R + ε := by
          rw [sub_zero]; gcongr; exact mem_closedBall_zero_iff.1 hx
  have kDF : ∀ x ∈ closedBall (0 : X) R,
      ‖fderiv ℝ (fderiv ℝ f) (z, x) - fderiv ℝ (fderiv ℝ f₀) (z, 0)‖ ≤ M * R + ε := by
    intro x hx
    have h1 := norm_sub_le_of_norm_fderiv_le_on_slice U ρ M (fderiv ℝ (fderiv ℝ f)) dDDF b3 hz
      (mem_ball_self hρ) (hSΩ x hx)
    have h2 := e2 _ hz0
    calc ‖fderiv ℝ (fderiv ℝ f) (z, x) - fderiv ℝ (fderiv ℝ f₀) (z, 0)‖ =
          ‖(fderiv ℝ (fderiv ℝ f) (z, x) - fderiv ℝ (fderiv ℝ f) (z, 0)) +
            (fderiv ℝ (fderiv ℝ f) (z, 0) - fderiv ℝ (fderiv ℝ f₀) (z, 0))‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ M * ‖x - 0‖ + ε := add_le_add h1 h2
      _ ≤ M * R + ε := by
          rw [sub_zero]; gcongr; exact mem_closedBall_zero_iff.1 hx
  have hLz : ∀ w ∈ U, fderiv ℝ (fun x => f₀ (w, x)) 0 = (fderiv ℝ f₀ (w, 0)).comp (inr ℝ ℂ X) :=
    fun w hw => ((dF₀ (w, 0) ⟨hw, mem_ball_self hρ⟩).hasFDerivAt.comp (0 : X)
      (hasFDerivAt_prodMk_right w (0 : X))).fderiv
  have hn0 : ∀ w : X, ‖((0 : ℂ), w)‖ = ‖w‖ := fun w => by simp [Prod.norm_def]
  have hn1 : ∀ v : ℂ, ‖(v, (0 : X))‖ = ‖v‖ := fun v => by simp [Prod.norm_def]
  constructor
  · rw [hLz z hz]
    have hd : ∀ x ∈ closedBall (0 : X) R, HasFDerivWithinAt (fun x => f (z, x))
        ((fderiv ℝ f (z, x)).comp (inr ℝ ℂ X)) (closedBall (0 : X) R) x := fun x hx =>
      ((dF (z, x) ⟨hz, hSΩ x hx⟩).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)).hasFDerivWithinAt
    have hbd : ∀ x ∈ closedBall (0 : X) R, ‖(fderiv ℝ f (z, x)).comp (inr ℝ ℂ X) -
        (fderiv ℝ f₀ (z, 0)).comp (inr ℝ ℂ X)‖ ≤ M * R + ε := by
      intro x hx
      calc ‖(fderiv ℝ f (z, x)).comp (inr ℝ ℂ X) - (fderiv ℝ f₀ (z, 0)).comp (inr ℝ ℂ X)‖ =
            ‖(fderiv ℝ f (z, x) - fderiv ℝ f₀ (z, 0)).comp (inr ℝ ℂ X)‖ := by rw [sub_comp]
        _ ≤ ‖fderiv ℝ f (z, x) - fderiv ℝ f₀ (z, 0)‖ * ‖inr ℝ ℂ X‖ := opNorm_comp_le _ _
        _ ≤ (M * R + ε) * 1 := mul_le_mul (kF x hx) (norm_inr_le_one ℝ ℂ X) (norm_nonneg _)
            (by positivity)
        _ = M * R + ε := mul_one _
    have := (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hbd
      hA hAB
    simpa only [add_sub_cancel_left] using this
  · -- the derivative
    have h1 : HasFDerivAt (fun w => f (w, a w + b w))
        ((fderiv ℝ f (z, A + B)).comp ((ContinuousLinearMap.id ℝ ℂ).prod
          (fderiv ℝ a z + fderiv ℝ b z))) z :=
      (dF (z, A + B) ⟨hz, hSΩ _ hAB⟩).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk (ha.hasFDerivAt.add hb.hasFDerivAt))
    have h2 : HasFDerivAt (fun w => f (w, a w))
        ((fderiv ℝ f (z, A)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ a z))) z :=
      (dF (z, A) ⟨hz, hSΩ _ hA⟩).hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk ha.hasFDerivAt)
    have hc : HasFDerivAt (fun w => fderiv ℝ f₀ (w, 0))
        ((fderiv ℝ (fderiv ℝ f₀) (z, 0)).comp (inl ℝ ℂ X)) z :=
      (dDF₀ (z, 0) hz0).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (0 : X))
    have hu : HasFDerivAt (fun w => ((0 : ℂ), b w)) ((0 : ℂ →L[ℝ] ℂ).prod (fderiv ℝ b z)) z :=
      (hasFDerivAt_const (0 : ℂ) z).prodMk hb.hasFDerivAt
    have h3 := hc.clm_apply hu
    have hN := (h1.sub h2).sub h3
    have heq : (fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ (fun x => f₀ (w, x)) 0 (b w))
        =ᶠ[𝓝 z] fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ f₀ (w, 0) ((0 : ℂ), b w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [hLz w hw]
      rfl
    rw [(hN.congr_of_eventuallyEq heq).fderiv]
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    set Da := fderiv ℝ a z
    set Db := fderiv ℝ b z
    set F := fderiv ℝ f
    set F₀ := fderiv ℝ f₀
    set H₀ := fderiv ℝ (fderiv ℝ f₀)
    have p1 : ((v, Da v + Db v) : ℂ × X) = (v, 0) + ((0 : ℂ), Da v) + ((0 : ℂ), Db v) := by
      ext <;> simp
    have p2 : ((v, Da v) : ℂ × X) = (v, 0) + ((0 : ℂ), Da v) := by
      ext <;> simp
    have hsym : H₀ (z, 0) (v, 0) ((0 : ℂ), B) = H₀ (z, 0) ((0 : ℂ), B) (v, 0) :=
      (hf₀.contDiffAt (hΩ.mem_nhds hz0)).isSymmSndFDerivAt (by simp) (v, 0) ((0 : ℂ), B)
    have hexp : ((fderiv ℝ f (z, A + B)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (Da + Db)) -
        (fderiv ℝ f (z, A)).comp ((ContinuousLinearMap.id ℝ ℂ).prod Da) -
        ((fderiv ℝ f₀ (z, 0)).comp ((0 : ℂ →L[ℝ] ℂ).prod Db) +
          ((fderiv ℝ (fderiv ℝ f₀) (z, 0)).comp (inl ℝ ℂ X)).flip ((0 : ℂ), B))) v =
        (F (z, A + B) - F (z, A)) ((0 : ℂ), Da v) + (F (z, A + B) - F₀ (z, 0)) ((0 : ℂ), Db v) +
          (F (z, A + B) (v, 0) - F (z, A) (v, 0) - H₀ (z, 0) ((0 : ℂ), B) (v, 0)) := by
      simp only [sub_apply, add_apply, comp_apply, prod_apply, id_apply, add_apply, zero_apply,
        flip_apply, inl_apply]
      rw [p1, p2, hsym]
      simp only [map_add]
      abel
    rw [hexp]
    -- T1
    have t1 : ‖(F (z, A + B) - F (z, A)) ((0 : ℂ), Da v)‖ ≤ M * ‖B‖ * (‖Da‖ * ‖v‖) := by
      have hl := norm_sub_le_of_norm_fderiv_le_on_slice U ρ M F dDF b2 hz (hSΩ _ hA)
        (hSΩ _ hAB)
      rw [add_sub_cancel_left] at hl
      calc _ ≤ ‖F (z, A + B) - F (z, A)‖ * ‖((0 : ℂ), Da v)‖ := le_opNorm _ _
        _ ≤ M * ‖B‖ * (‖Da‖ * ‖v‖) := mul_le_mul hl (by rw [hn0]; exact le_opNorm _ _)
            (norm_nonneg _) (by positivity)
    have t2 : ‖(F (z, A + B) - F₀ (z, 0)) ((0 : ℂ), Db v)‖ ≤ (M * R + ε) * (‖Db‖ * ‖v‖) := by
      calc _ ≤ ‖F (z, A + B) - F₀ (z, 0)‖ * ‖((0 : ℂ), Db v)‖ := le_opNorm _ _
        _ ≤ (M * R + ε) * (‖Db‖ * ‖v‖) := mul_le_mul (kF _ hAB)
            (by rw [hn0]; exact le_opNorm _ _) (norm_nonneg _) (by positivity)
    have t3 : ‖F (z, A + B) (v, 0) - F (z, A) (v, 0) - H₀ (z, 0) ((0 : ℂ), B) (v, 0)‖ ≤
        (M * R + ε) * ‖v‖ * ‖B‖ := by
      set ψ : X →L[ℝ] Y := (apply ℝ Y ((v, (0 : X)) : ℂ × X)).comp ((H₀ (z, 0)).comp (inr ℝ ℂ X))
      have hψ : ∀ w, ψ w = H₀ (z, 0) ((0 : ℂ), w) (v, 0) := fun w => rfl
      have hd : ∀ x ∈ closedBall (0 : X) R, HasFDerivWithinAt (fun x => F (z, x) (v, 0))
          ((apply ℝ Y ((v, (0 : X)) : ℂ × X)).comp ((fderiv ℝ F (z, x)).comp (inr ℝ ℂ X)))
          (closedBall (0 : X) R) x := fun x hx =>
        ((apply ℝ Y ((v, (0 : X)) : ℂ × X)).hasFDerivAt.comp x
          ((dDF (z, x) ⟨hz, hSΩ x hx⟩).hasFDerivAt.comp x
            (hasFDerivAt_prodMk_right z x))).hasFDerivWithinAt
      have happ : ‖apply ℝ Y ((v, (0 : X)) : ℂ × X)‖ ≤ ‖v‖ := by
        refine opNorm_le_bound _ (norm_nonneg v) fun T => ?_
        rw [apply_apply, mul_comm, ← hn1 v]
        exact T.le_opNorm _
      have hbd : ∀ x ∈ closedBall (0 : X) R,
          ‖(apply ℝ Y ((v, (0 : X)) : ℂ × X)).comp ((fderiv ℝ F (z, x)).comp (inr ℝ ℂ X)) - ψ‖ ≤
            (M * R + ε) * ‖v‖ := by
        intro x hx
        have heq2 : (apply ℝ Y ((v, (0 : X)) : ℂ × X)).comp ((fderiv ℝ F (z, x)).comp
            (inr ℝ ℂ X)) - ψ = (apply ℝ Y ((v, (0 : X)) : ℂ × X)).comp
              ((fderiv ℝ F (z, x) - H₀ (z, 0)).comp (inr ℝ ℂ X)) := by
          rw [sub_comp, comp_sub]
        rw [heq2]
        calc _ ≤ ‖apply ℝ Y ((v, (0 : X)) : ℂ × X)‖ *
              ‖(fderiv ℝ F (z, x) - H₀ (z, 0)).comp (inr ℝ ℂ X)‖ := opNorm_comp_le _ _
          _ ≤ ‖v‖ * (‖fderiv ℝ F (z, x) - H₀ (z, 0)‖ * ‖inr ℝ ℂ X‖) :=
              mul_le_mul happ (opNorm_comp_le _ _) (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖v‖ * ((M * R + ε) * 1) := by
              gcongr
              · exact kDF x hx
              · exact norm_inr_le_one ℝ ℂ X
          _ = (M * R + ε) * ‖v‖ := by ring
      have := (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hbd
        hA hAB
      simpa only [add_sub_cancel_left, hψ] using this
    calc _ ≤ ‖(F (z, A + B) - F (z, A)) ((0 : ℂ), Da v) +
            (F (z, A + B) - F₀ (z, 0)) ((0 : ℂ), Db v)‖ +
          ‖F (z, A + B) (v, 0) - F (z, A) (v, 0) - H₀ (z, 0) ((0 : ℂ), B) (v, 0)‖ :=
          norm_add_le _ _
      _ ≤ (M * ‖B‖ * (‖Da‖ * ‖v‖) + (M * R + ε) * (‖Db‖ * ‖v‖)) + (M * R + ε) * ‖v‖ * ‖B‖ :=
          add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
      _ = ((M * R + ε) * (‖B‖ + ‖Db‖) + M * ‖B‖ * ‖Da‖) * ‖v‖ := by ring

end DbarRegularity

open DbarRegularity

open Metric

theorem solution {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set ℂ) (hU : IsOpen U) (ρ M ε : ℝ) (f f₀ : ℂ × X → Y)
    (hf : ContDiffOn ℝ 3 f (U ×ˢ ball (0 : X) ρ)) (hf₀ : ContDiffOn ℝ 2 f₀ (U ×ˢ ball (0 : X) ρ))
    (hM : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M)
    (hε : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε)
    (a b : ℂ → X) (z : ℂ) (hz : z ∈ U) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hab : ‖a z‖ + ‖b z‖ < ρ) :
    ‖f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * ‖b z‖ ∧
      ‖fderiv ℝ (fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ (fun x => f₀ (w, x)) 0 (b w))
          z‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * (‖b z‖ + ‖fderiv ℝ b z‖) + M * ‖b z‖ * ‖fderiv ℝ a z‖ :=
  norm_superposition_remainder_and_fderiv_le_aux U hU ρ M ε f f₀ hf hf₀ hM hε a b z hz ha hb hab
