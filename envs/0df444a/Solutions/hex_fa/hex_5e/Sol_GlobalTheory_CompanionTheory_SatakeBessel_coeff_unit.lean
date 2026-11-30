-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.coeff_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:13.816158+00:00
-- url     : https://prove2.me/submissions/8f6a505b-f869-4958-8334-febd40505f4a

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
import Theorems.hex_50.hex_b7.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_comm
import Theorems.hex_9a.hex_1f.Thm_GlobalTheory_CompanionTheory_SatakeBessel_det_dg
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_CompanionTheory_SatakeBessel_inP_dg
import Theorems.hex_b4.hex_75.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_mul_col
import Theorems.hex_c6.hex_c9.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_mem_integralGL
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_CompanionTheory_SatakeBessel_modulus_unit
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.SatakeBessel
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (hL0 : L0) (hψ : PsiOK ψ) (hn : 1 < n) (i₀ : Fin n) (h₀ : (i₀ : ℕ) = 0)
    {ρ : Representation ℂ (GL (Fin n) F) V} {l : V →ₗ[ℂ] ℂ} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hB : Inv ρ ψ l 1 B) (v : V) (hv : ∀ g ∈ integralGL F n, ρ g v = v) (s : Fˣ)
    (e : (𝒪[F])ˣ) (x : Fin (0 + 1) → F) :
    B (ρ (dg i₀ s) v) (ρ (col n 0 fun i => ((e : 𝒪[F]) : F) * x i) (ρ (dg i₀ s) v)) =
      B (ρ (dg i₀ s) v) (ρ (col n 0 x) (ρ (dg i₀ s) v)) := by
  set t : Fˣ := Units.map (𝒪[F]).subtype.toMonoidHom e with ht
  have hcoe : (t : F) = ((e : 𝒪[F]) : F) := rfl
  set g : GL (Fin n) F := dg i₀ t with hg
  set u : V := ρ (dg i₀ s) v with hu
  have hgK : g ∈ integralGL F n := dg_mem_integralGL i₀ e
  have hgu : ρ g u = u := by
    rw [hu, ← Module.End.mul_apply, ← map_mul, hg, dg_comm, map_mul, Module.End.mul_apply, hv _ hgK]
  have hm := dg_mul_col hn i₀ h₀ t x
  have hmod : Measures.modulus (t : F) = 1 := modulus_unit μ hL0 hψ t
    (by rw [hcoe]; exact (e : 𝒪[F]).2)
    (by
      have : ((t⁻¹ : Fˣ) : F) = (((e⁻¹ : (𝒪[F])ˣ) : 𝒪[F]) : F) := by
        rw [ht, ← map_inv]; rfl
      rw [this]; exact ((e⁻¹ : (𝒪[F])ˣ) : 𝒪[F]).2)
  have hq := hB.quasi g (inP_dg i₀ h₀ t) u (ρ (col n 0 x) u)
  rw [hg, det_dg, hmod, ← hg, hgu] at hq
  simp only [NNReal.coe_one, Complex.ofReal_one, one_pow, one_mul] at hq
  have h1 : ρ (col n 0 fun i => ((e : 𝒪[F]) : F) * x i) u = ρ g (ρ (col n 0 x) u) := by
    have hm' : (col n 0 fun i => ((e : 𝒪[F]) : F) * x i) * g = g * col n 0 x := hm.symm
    calc ρ (col n 0 fun i => ((e : 𝒪[F]) : F) * x i) u
        = ρ (col n 0 fun i => ((e : 𝒪[F]) : F) * x i) (ρ g u) := by rw [hgu]
      _ = ρ ((col n 0 fun i => ((e : 𝒪[F]) : F) * x i) * g) u := by
        rw [map_mul, Module.End.mul_apply]
      _ = ρ (g * col n 0 x) u := by rw [hm']
      _ = ρ g (ρ (col n 0 x) u) := by rw [map_mul, Module.End.mul_apply]
  rw [h1, hq]
end GlobalTheory.CompanionTheory.SatakeBessel
