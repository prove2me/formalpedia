-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:56:56.359194+00:00
-- url     : https://prove2.me/submissions/e9a34fe2-4b65-4d95-aa84-0bacfd43f9e7

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
import Theorems.hex_07.hex_87.Thm_GlobalTheory_CompanionTheory_SatakeBessel_image_sc
import Theorems.hex_2f.hex_b2.Thm_GlobalTheory_CompanionTheory_SatakeBessel_exists_unit_of_one_add
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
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
theorem _root_.solution (hL2 : L2) (hψ : PsiOK ψ) (f : (Fin (0 + 1) → F) → ℂ) (c' : ℕ)
    (ht : ∀ x y, (∀ i, ∃ t ∈ 𝒪[F], y i = (uniformizer F : F) ^ c' * t) → f (x + y) = f x)
    (hu : ∀ e : (𝒪[F])ˣ, ∀ x, f (fun i => ((e : 𝒪[F]) : F) * x i) = f x) (M : ℕ) (hM : 1 ≤ M) :
    ∫ x in lat F (0 + 1) M, ψ (-x (Fin.last 0)) * f x ∂(Measure.pi fun _ => μ) =
      ∫ x in lat F (0 + 1) 1, ψ (-x (Fin.last 0)) * f x ∂(Measure.pi fun _ => μ) := by
  have hp0 : (uniformizer F : F) ≠ 0 := (uniformizerUnit F).ne_zero
  have h := hL2 F μ ψ hψ 0 0 c' f ht ?_ (sc (uniformizerUnit F ^ M)⁻¹) ?_
  · rw [image_sc _ 0 M (fun x => ?_)] at h
    · exact h
    · simp [hp0]
  · intro g hg x
    obtain ⟨y, hy, e⟩ := hg 0 0
    obtain ⟨u, hu'⟩ := exists_unit_of_one_add y (by simpa using hy)
    have hmv : ((g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) F)) *ᵥ x = fun i => ((u : 𝒪[F]) : F) * x i := by
      ext i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      have e' : (g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) F) 0 0 = 1 + (uniformizer F : F) * y := by
        have := e
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, zero_add, pow_one] at this
        rw [← this]; ring
      simp [mulVec, dotProduct, e', hu']
    rw [hmv]
    exact hu u x
  · intro i j
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    refine ⟨(uniformizer F : F) ^ k, (𝒪[F]).pow_mem (uniformizer F).2 _, ?_⟩
    obtain rfl : i = j := (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm
    have : (sc (uniformizerUnit F ^ (k + 1))⁻¹)⁻¹ = diagGL F (0 + 1) fun _ => uniformizerUnit F ^ (k + 1) := by
      rw [sc, ← map_inv]
      congr 1
    rw [this]
    simp [pow_succ]
    ring
end GlobalTheory.CompanionTheory.SatakeBessel
