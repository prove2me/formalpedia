-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.one_mem_zetaIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:28.44983+00:00
-- url     : https://prove2.me/submissions/28cc0ae3-60a0-43cb-a674-f182d00e981c

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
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
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (hπ : IsSmooth π)
    [Nontrivial V] : (1 : RatFunc ℂ) ∈ zetaIdeal π μ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one F n).mem_iff.1
    ((hπ v).mem_nhds (one_mem (stabilizerOf π v)))
  set K := congruenceSubgroup F n m with hKdef
  have hKc : IsCompact (K : Set (GL (Fin n) F)) := isCompact_congruenceSubgroup F n m
  have hKo : IsOpen (K : Set (GL (Fin n) F)) := isOpen_congruenceSubgroup F n m
  have hvK : v ∈ fixedVectors π K := fun k hk => hm hk

  obtain ⟨f0, hf0⟩ : ∃ f0 : Module.Dual ℂ (fixedVectors π K), f0 ⟨v, hvK⟩ = 1 := by
    have hne : (⟨v, hvK⟩ : fixedVectors π K) ≠ 0 := fun h => hv (congrArg Subtype.val h)
    have hnot : ¬ ∀ g : Module.Dual ℂ (fixedVectors π K), g ⟨v, hvK⟩ = 0 := fun h =>
      hne ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
    obtain ⟨g, hg⟩ := not_forall.1 hnot
    exact ⟨(g ⟨v, hvK⟩)⁻¹ • g, by simp [hg]⟩
  set ℓ : Module.Dual ℂ V := f0 ∘ₗ fixedProj π hπ hKc hKo with hℓdef
  have hℓK : ∀ k ∈ K, ∀ x, ℓ (π k x) = ℓ x := fun k hk x => by
    simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, fixedProj_apply_act hπ hKc hKo hk]
  have hℓ : ℓ ∈ smoothVectors (Representation.dual π) :=
    mem_smoothVectors_of_mem_fixedVectors hKo (mem_fixedVectors_dual.2 hℓK)
  have hℓv : ℓ v = 1 := by
    have : fixedProj π hπ hKc hKo v = ⟨v, hvK⟩ := Subtype.ext (fixedProj_apply_of_mem hπ hKc hKo hvK)
    simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, this, hf0]

  set S : Set (Matrix (Fin n) (Fin n) F) := Units.val '' (K : Set (GL (Fin n) F)) with hSdef
  have hSo : IsOpen S := (Measures.isOpenEmbedding_val F n).isOpenMap _ hKo
  have hSc : IsCompact S := hKc.image Units.continuous_val
  set Φ : Matrix (Fin n) (Fin n) F → ℂ := S.indicator 1 with hΦdef
  have hΦ : IsSchwartzBruhat Φ := by
    refine ⟨?_, HasCompactSupport.intro hSc fun X hX => Set.indicator_of_notMem hX _⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro X
    by_cases hX : X ∈ S
    · exact ⟨S, hSo, hX, fun Y hY => by simp [Φ, Set.indicator_of_mem hY, Set.indicator_of_mem hX]⟩
    · exact ⟨Sᶜ, hSc.isClosed.isOpen_compl, hX, fun Y hY => by
        simp [Φ, Set.indicator_of_notMem hY, Set.indicator_of_notMem hX]⟩
  have hΦg : ∀ g : GL (Fin n) F, Φ (g : Matrix (Fin n) (Fin n) F) =
      (K : Set (GL (Fin n) F)).indicator 1 g := fun g => by
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg, hΦdef, Set.indicator_of_mem (Set.mem_image_of_mem _ hg)]
      rfl
    · rw [Set.indicator_of_notMem hg, hΦdef, Set.indicator_of_notMem]
      rintro ⟨g', hg', hgg'⟩
      exact hg (Units.val_injective hgg' ▸ hg')

  have hZ : ∀ s, zetaIntegral μ Φ (matrixCoeff π v ℓ) s = (μ.real (K : Set (GL (Fin n) F)) : ℂ) := by
    intro s
    rw [zetaIntegral]
    have hfun : (fun g : GL (Fin n) F => Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g *
        detPow g (s + ((n : ℂ) - 1) / 2)) = (K : Set (GL (Fin n) F)).indicator fun _ => (1 : ℂ) := by
      funext g
      rw [hΦg g]
      by_cases hg : g ∈ K
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, matrixCoeff, hvK g hg, hℓv,
          detPow_of_mem_integralGL (congruenceSubgroup_le F n m hg)]
        simp
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
        simp
    rw [hfun, integral_indicator_const _ hKo.measurableSet]
    simp
  have hmem : RatFunc.C (μ.real (K : Set (GL (Fin n) F)) : ℂ) ∈ zetaSet π μ :=
    ⟨Φ, v, ℓ, hΦ, hℓ, 0, fun s _ => by rw [hZ, RatFunc.eval_C]; rfl⟩
  have hpos : (μ.real (K : Set (GL (Fin n) F)) : ℂ) ≠ 0 := by
    have : 0 < μ.real (K : Set (GL (Fin n) F)) :=
      ENNReal.toReal_pos (hKo.measure_ne_zero μ ⟨1, K.one_mem⟩) hKc.measure_lt_top.ne
    exact_mod_cast this.ne'
  have h1 : (1 : RatFunc ℂ) = ((μ.real (K : Set (GL (Fin n) F)) : ℂ))⁻¹ •
      RatFunc.C (μ.real (K : Set (GL (Fin n) F)) : ℂ) := by
    rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, ← map_mul, inv_mul_cancel₀ hpos, map_one]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end GroundTheory.Automorphic.GodementJacquet
