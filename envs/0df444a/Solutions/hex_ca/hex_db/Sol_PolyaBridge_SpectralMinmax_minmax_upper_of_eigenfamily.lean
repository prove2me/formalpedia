-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.minmax_upper_of_eigenfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:14.082772+00:00
-- url     : https://prove2.me/submissions/c3727ce6-de94-40ae-b5a1-f57abfb7b687

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_05.hex_40.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_value_le
public import Theorems.hex_60.hex_87.Thm_PolyaBridge_CompactSpectral_norm_sq_sum_orthonormal
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form
public import Theorems.hex_8d.hex_27.Thm_PolyaBridge_CoreMinmax_formRayleigh_le_of_energy_bound

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j) :
    CoreMinmax.formMinmaxOn B J ⊤ j ≤ ENNReal.ofReal (1 / f.values (j - 1)) := by
  classical
  have hMuPos : 0 < f.values (j - 1) := f.positive (j - 1) (by omega)
  let u : Fin j → V := fun i => (1 / f.values i) • CoerciveForm.solution J B hB (f.vectors i)
  have hJu : ∀ i : Fin j, J (u i) = f.vectors i := by
    intro i
    change J ((1 / f.values i) • CoerciveForm.solution J B hB (f.vectors i)) = f.vectors i
    rw [map_smul]
    change (1 / f.values i) • CoerciveForm.formInverse J B hB (f.vectors i) = f.vectors i
    rw [f.eigenvector i i.isLt, smul_smul, one_div,
      inv_mul_cancel₀ (f.positive i i.isLt).ne', one_smul]
  have hForm : ∀ (i : Fin j) (v : V),
      B (u i) v = (1 / f.values i) * ⟪f.vectors i, J v⟫_ℝ := by
    intro i v
    simp only [u, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      CoerciveForm.solution_form]
  have huLI : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp J.toLinearMap
    change LinearIndependent ℝ (fun i : Fin j => J (u i))
    simp_rw [hJu]
    exact f.orthonormal.linearIndependent
  have hJuSum : ∀ c : Fin j → ℝ,
      J (CoreMinmax.synthesis u c) = ∑ i, c i • f.vectors i := by
    intro c
    simp only [CoreMinmax.synthesis_apply, map_sum, map_smul, hJu]
  have hNormSum : ∀ c : Fin j → ℝ,
      ‖J (CoreMinmax.synthesis u c)‖ ^ 2 = ∑ i, c i ^ 2 := by
    intro c
    rw [hJuSum]
    exact CompactSpectral.norm_sq_sum_orthonormal f.orthonormal c
  have hFormSum : ∀ c : Fin j → ℝ,
      B (CoreMinmax.synthesis u c) (CoreMinmax.synthesis u c) =
        ∑ i : Fin j, (1 / f.values i) * c i ^ 2 := by
    intro c
    change B (∑ i : Fin j, c i • u i) (CoreMinmax.synthesis u c) = _
    rw [map_sum, ContinuousLinearMap.sum_apply]
    simp_rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hForm, hJuSum, f.orthonormal.inner_right_fintype c]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hInvLe : ∀ i : Fin j, 1 / f.values i ≤ 1 / f.values (j - 1) := by
    intro i
    exact one_div_le_one_div_of_le (f.positive (j - 1) (by omega))
      (f.value_le i.isLt (by omega) (by omega))
  have hEnergy : ∀ c : Fin j → ℝ,
      B (CoreMinmax.synthesis u c) (CoreMinmax.synthesis u c) ≤
        (1 / f.values (j - 1)) * ‖J (CoreMinmax.synthesis u c)‖ ^ 2 := by
    intro c
    rw [hFormSum, hNormSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hInvLe i) (sq_nonneg _)
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range u)
  have hWdim : Module.finrank ℝ W = j := by
    dsimp [W]
    rw [finrank_span_eq_card huLI, Fintype.card_fin]
  have hRayleigh : ∀ x ∈ W,
      CoreMinmax.formRayleigh B J x ≤ ENNReal.ofReal (1 / f.values (j - 1)) := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    apply CoreMinmax.formRayleigh_le_of_energy_bound B J
      (by positivity : 0 ≤ 1 / f.values (j - 1))
    have hcx : CoreMinmax.synthesis u c = x := by
      simpa only [CoreMinmax.synthesis_apply] using hc
    simpa only [hcx] using hEnergy c
  calc
    CoreMinmax.formMinmaxOn B J ⊤ j ≤
        ⨆ (x : V) (_ : x ∈ W) (_ : x ≠ 0), CoreMinmax.formRayleigh B J x :=
      iInf_le_of_le W (iInf_le_of_le (le_top : W ≤ ⊤) (iInf_le_of_le hWdim le_rfl))
    _ ≤ ENNReal.ofReal (1 / f.values (j - 1)) :=
      iSup_le fun x => iSup_le fun hx => iSup_le fun _ => hRayleigh x hx
end PolyaBridge.SpectralMinmax
