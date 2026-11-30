-- Prove2me | solution 1 for posDef_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:35.385034+00:00
-- url     : https://prove2.me/submissions/d1433d67-8a1c-42ff-bafb-f3cdf860c129

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_59.hex_81.Thm_qform_smul
public import Theorems.hex_55.hex_02.Thm_qform_sub_le
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (A : Fin m → Fin m → ℂ) (hA : ∀ c : Fin m → ℂ, c ≠ 0 → 0 < qform A c) :
    ∃ η > 0, ∀ B : Fin m → Fin m → ℂ, (∀ i j, ‖B i j - A i j‖ < η) →
      ∀ c : Fin m → ℂ, c ≠ 0 → 0 < qform B c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun B _ c hc => absurd (Subsingleton.elim c 0) hc⟩
  have hcont : Continuous (qform A) := by
    unfold qform; fun_prop
  have hne : (sphere (0 : Fin m → ℂ) 1).Nonempty := by
    haveI : Nontrivial (Fin m → ℂ) := by
      haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      infer_instance
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨c0, hc0, hmin⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).exists_isMinOn hne
    hcont.continuousOn
  have hc0ne : c0 ≠ 0 := by
    rintro rfl; simp at hc0
  set δ := qform A c0
  have hδ : 0 < δ := hA c0 hc0ne
  refine ⟨δ / (m ^ 2 + 1), by positivity, fun B hB c hc => ?_⟩
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set c' : Fin m → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c
  have hc'1 : ‖c'‖ = 1 := by
    simp only [c', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    field_simp
  have hcc : c = ((‖c‖ : ℝ) : ℂ) • c' := by
    simp only [c', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcn.ne', Complex.ofReal_one,
      one_smul]
  have hAc' : δ ≤ qform A c' := hmin (by simpa using hc'1)
  have hle := qform_sub_le A B c' hc'1.le (η := δ / (m ^ 2 + 1)) fun i j => (hB i j).le
  have hB' : 0 < qform B c' := by
    have h1 : (m : ℝ) ^ 2 * (δ / (m ^ 2 + 1)) < δ := by
      rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have := (abs_le.1 hle).1
    linarith
  rw [hcc, qform_smul]
  positivity
