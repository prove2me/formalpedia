-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sum_psiN_conj_unipC_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:28.838433+00:00
-- url     : https://prove2.me/submissions/c58704d3-7586-4ea8-bc37-c3c0351139a8

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Theorems.hex_91.hex_32.Thm_GroundTheory_Automorphic_Spherical_residueChar_ne_one
import Theorems.hex_be.hex_8e.Thm_GroundTheory_Automorphic_Spherical_psiN_conj_unipC
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) {l : Fin n → ℤ} {S : Finset (Fin n)} {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hi : i ∈ S) (hj : j ∉ S) (hl : l j = l i + 1) :
    ∑ c : Pairs S → 𝓀[F], Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l)) = 0 := by
  classical
  set G : Pairs S → 𝓀[F] → ℂ := fun p x => if (p.1.2 : ℕ) = p.1.1 + 1 then
    ψ₀ (π ^ (l p.1.1 - l p.1.2) * ((residueLift F x : 𝒪[F]) : F)) else 1 with hG
  have key := Finset.prod_univ_sum (fun _ : Pairs S => (Finset.univ : Finset 𝓀[F])) G
  rw [Fintype.piFinset_univ] at key
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hzero : ∑ c : Pairs S → 𝓀[F], ∏ p, G p (c p) = 0 := by
    rw [← key]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨(i, j), hi, hj, hlt⟩ : Pairs S)) ?_
    simp only [hG, if_pos hij]
    rw [show l i - l j = -1 by omega, _root_.zpow_neg_one]
    exact AddChar.sum_eq_zero_of_ne_one (residueChar_ne_one ψ₀ hψ₀ hψ₁)
  calc _ = ∑ c : Pairs S → 𝓀[F], ∏ p, G p (c p) :=
        Finset.sum_congr rfl fun c _ => psiN_conj_unipC ψ₀ l S c
    _ = 0 := hzero
end GroundTheory.Automorphic.Spherical
