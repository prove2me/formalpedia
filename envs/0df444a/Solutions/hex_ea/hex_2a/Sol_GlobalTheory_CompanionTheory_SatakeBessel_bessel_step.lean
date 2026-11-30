-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.bessel_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:39:57.052212+00:00
-- url     : https://prove2.me/submissions/e6d0a5a9-3578-4a43-9e80-aa22c995b92f

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
import Theorems.hex_c6.hex_cb.Thm_GlobalTheory_CompanionTheory_SatakeBessel_bessel
import Theorems.hex_9d.hex_91.Thm_GlobalTheory_CompanionTheory_SatakeBessel_torusPow_eq_dg
import Theorems.hex_26.hex_77.Thm_GlobalTheory_CompanionTheory_SatakeBessel_lat_facts
import Theorems.hex_37.hex_f1.Thm_GlobalTheory_CompanionTheory_SatakeBessel_vol_rel
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_CompanionTheory_SatakeBessel_proj
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_CompanionTheory_SatakeBessel_orth
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_CompanionTheory_SatakeBessel_key
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b0.hex_07.Thm_GroundTheory_Automorphic_Spherical_qF_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
namespace GlobalTheory.CompanionTheory.SatakeBessel
theorem _root_.solution : L0 → L1 → L2 → L3 → ColumnsMirabolic → L5 := by
  intro hL0 _ hL2 hL3 hL3c F _ _ _ _ _ _ μ _ ψ hψ n V _ _ ρ hs l B B' hn hB hC v hv
  have hlt : 0 + 1 < n := by omega
  have h₀ : (((⟨0, by omega⟩ : Fin n)) : ℕ) = 0 := rfl
  have hp0 : (uniformizer F : F) ≠ 0 := (uniformizerUnit F).ne_zero
  have hO : (uniformizer F : F) ∈ 𝒪[F] := (uniformizer F).2
  have hcoe : ∀ j : ℕ, ((uniformizerUnit F ^ j : Fˣ) : F) = (uniformizer F : F) ^ j := fun j => by
    simp

  have hU : ∀ (x : Fin (0 + 1) → F) (u u' : V),
      B (ρ (col n 0 x) u) (ρ (col n 0 x) u') = B u u' := by
    intro x u u'
    obtain ⟨-, -, hx, -⟩ := hL3c F μ ψ hψ n 0 hlt
    obtain ⟨hP, -, hd, -⟩ := hx x
    rw [hB.quasi _ hP u u', hd]
    simp
  choose W hW1 hW2 using fun j : ℕ => hL3 F μ ψ hψ n V ρ hs 0 (j + 1)
    (fun _ => ((uniformizerUnit F ^ j : Fˣ) : F)) v
  set Vj : ℕ → ℝ := fun j => (Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) (j + 1)) with hVj
  have hVpos : ∀ j, 0 < Vj j := fun j => (lat_facts (μ := μ) hL0 hψ (j + 1)).2
  have hVne : ∀ j, ((Vj j : ℝ) : ℂ) ≠ 0 := fun j => by exact_mod_cast (hVpos j).ne'
  have hWW : ∀ j, B (W j) (W j) = ((Vj j : ℝ) : ℂ) * B (W j) v := fun j =>
    proj hψ B hU (j + 1) (lat_facts (μ := μ) hL0 hψ (j + 1)).1 _ v (W j) (hW1 j) (hW2 j)

  have hWo : ∀ i j, i < j → B (W i) (W j) = 0 := by
    intro i j hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    obtain ⟨x₀, hx₀, hne⟩ := hψ.2.1
    have hpi : (uniformizer F : F) ^ i ≠ 0 := pow_ne_zero _ hp0
    set y : Fin (0 + 1) → F := fun _ => ((uniformizer F : F) ^ i)⁻¹ * x₀ with hy
    have hyi : y ∈ lat F (0 + 1) (i + 1) := fun k => by
      have : (uniformizer F : F) ^ (i + 1) * y k = (uniformizer F : F) * x₀ := by
        simp only [hy]; field_simp; ring
      rw [this]; exact hx₀
    have hval : (uniformizer F : F) ^ (i + 1 + d) * (((uniformizer F : F) ^ i)⁻¹ * x₀) =
        (uniformizer F : F) ^ d * ((uniformizer F : F) * x₀) := by
      field_simp; ring
    have hint : (uniformizer F : F) ^ d * ((uniformizer F : F) * x₀) ∈ 𝒪[F] :=
      (𝒪[F]).mul_mem ((𝒪[F]).pow_mem hO _) hx₀
    have hyj : y ∈ lat F (0 + 1) (i + 1 + d + 1) := fun k => by
      have : (uniformizer F : F) ^ (i + 1 + d + 1) * y k =
          (uniformizer F : F) * ((uniformizer F : F) ^ d * ((uniformizer F : F) * x₀)) := by
        simp only [hy]; rw [pow_succ, mul_comm _ (uniformizer F : F), mul_assoc, hval]
      rw [this]; exact (𝒪[F]).mul_mem hO hint
    have d1 : (fun _ : Fin (0 + 1) => ((uniformizerUnit F ^ i : Fˣ) : F)) ⬝ᵥ y = x₀ := by
      simp [dotProduct, hy, hpi]
    have d2 : (fun _ : Fin (0 + 1) => ((uniformizerUnit F ^ (i + 1 + d) : Fˣ) : F)) ⬝ᵥ y =
        (uniformizer F : F) ^ d * ((uniformizer F : F) * x₀) := by
      rw [← hval]
      simp [dotProduct, hy]
    have h1 := hW2 i y hyi
    have h2 := hW2 (i + 1 + d) y hyj
    rw [d1] at h1
    rw [d2, hψ.1 _ hint, one_smul] at h2
    exact orth B hU y _ _ _ hne h1 h2
  set w : ℕ → V := fun j => (((Vj j : ℝ) : ℂ)⁻¹) • W j with hw
  have hconj : ∀ j, starRingEnd ℂ (((Vj j : ℝ) : ℂ)⁻¹) = ((Vj j : ℝ) : ℂ)⁻¹ := fun j => by
    rw [map_inv₀, Complex.conj_ofReal]
  have hwv : ∀ j, B (w j) v = ((Vj j : ℝ) : ℂ)⁻¹ * B (W j) v := fun j => by
    simp only [hw, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hconj]
  have h2 : ∀ j, B (w j) v = B (w j) (w j) := fun j => by
    have : B (w j) (w j) = ((Vj j : ℝ) : ℂ)⁻¹ * (((Vj j : ℝ) : ℂ)⁻¹ * B (W j) (W j)) := by
      simp only [hw, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hconj, map_smul]
    rw [this, hwv, hWW, inv_mul_cancel_left₀ (hVne j)]
  have h1 : ∀ j, B v (w j) = B (w j) (w j) := fun j => by
    rw [← hB.herm (w j) v, h2, hB.herm]
  have h3 : ∀ i j, i ≠ j → B (w i) (w j) = 0 := by
    intro i j hij
    have hz : B (W i) (W j) = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hWo i j h
      · rw [← hB.herm (W j) (W i), hWo j i h, map_zero]
    simp only [hw, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_smul, hz, mul_zero]
  have hV₀ := (lat_facts (μ := μ) hL0 hψ 1).2
  have hterm : ∀ j : ℕ, (qF F : ℝ) ^ (j * (n - 2)) *
      (B' (ρ (torusPow F n (Pi.single ⟨0, by omega⟩ (j : ℤ))) v)
        (ρ (torusPow F n (Pi.single ⟨0, by omega⟩ (j : ℤ))) v)).re =
      (Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) 1) * (B (w j) (w j)).re := by
    intro j
    have hk := key (μ := μ) hL0 hL2 hL3c hψ hn ⟨0, by omega⟩ h₀ hs hB hC v hv j
    rw [← hW1 j (B v)] at hk
    rw [torusPow_eq_dg, hk]
    have hmod : (Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) = ((qF F : ℝ)⁻¹) ^ j := by
      rw [hcoe, map_pow, modulus_uniformizer]
      simp
    have hvol := vol_rel (μ := μ) hL0 hψ (uniformizerUnit F ^ j) (j + 1) 1 (fun x => by
      have : (uniformizer F : F) ^ 1 * (((uniformizerUnit F ^ j : Fˣ) : F) * x) =
          (uniformizer F : F) ^ (j + 1) * x := by
        rw [hcoe]; ring
      rw [this])
    have hBv : B v (W j) = ((Vj j : ℝ) : ℂ) * B (w j) (w j) := by
      rw [← h1 j]
      simp only [hw, map_smul, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hVne j)]
    have hq : ((qF F : ℝ)) ≠ 0 := by exact_mod_cast (qF_pos (F := F)).ne'
    have hn2 : n - 1 - 1 = n - 2 := by omega
    set r : ℝ := (Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) with hr
    have hrq : (qF F : ℝ) ^ (j * (n - 2)) * r ^ (n - 2) = 1 := by
      rw [hmod, pow_mul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_pow]
    rw [hBv, hvol, hn2]
    have e : ((r : ℝ) : ℂ) * (((r : ℝ) : ℂ) ^ (n - 2) * (((Vj j : ℝ) : ℂ) * B (w j) (w j))) =
        ((r * r ^ (n - 2) * Vj j : ℝ) : ℂ) * B (w j) (w j) := by
      push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    calc (qF F : ℝ) ^ (j * (n - 2)) * (r * r ^ (n - 2) * Vj j * (B (w j) (w j)).re)
        = ((qF F : ℝ) ^ (j * (n - 2)) * r ^ (n - 2)) * (r * Vj j * (B (w j) (w j)).re) := by ring
      _ = _ := by rw [hrq, one_mul]
  refine ⟨(Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) 1) * (B v v).re, fun T => ?_⟩
  calc _ = ∑ j ∈ Finset.range T,
        (Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) 1) * (B (w j) (w j)).re :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = (Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) 1) *
        ∑ j ∈ Finset.range T, (B (w j) (w j)).re := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (bessel B hB.psd v w h1 h2 h3 T) hV₀.le
end GlobalTheory.CompanionTheory.SatakeBessel
