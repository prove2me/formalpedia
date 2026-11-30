-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_finset_span_leviJacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:07.073557+00:00
-- url     : https://prove2.me/submissions/58dfbcf2-9603-461f-9ea5-fe411f61df2a

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Theorems.hex_26.hex_67.Thm_GroundTheory_Automorphic_Parabolic_exists_leviPar_mul_integral
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_61.hex_6e.Thm_GroundTheory_Automorphic_Parabolic_Refines_coe_leviIncl
import Theorems.hex_76.hex_ee.Thm_GroundTheory_Automorphic_Parabolic_exists_congruence_fixed
import Theorems.hex_95.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_isCompact_subgroupOf_levi
import Theorems.hex_64.hex_4a.Thm_GroundTheory_Automorphic_Parabolic_isOpen_subgroupOf_levi
import Theorems.hex_19.hex_46.Thm_GroundTheory_Automorphic_Parabolic_leviProj_leviIncl
import Theorems.hex_a6.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical_iff_leviProj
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ}
variable {U : Type*} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (levi F n β) U}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (hρ : IsSmooth ρ) {v : U}
    (hv : Submodule.span ℂ (Set.range fun g : levi F n β => ρ g v) = ⊤) :
    ∃ S : Finset (LeviJacquetModule β γ ρ),
      Submodule.span ℂ {x | ∃ m, ∃ s ∈ S, x = leviJacquetRep h ρ m s} = ⊤ := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_congruence_fixed hρ v
  set K₀ : Subgroup (levi F n β) := (integralGL F n).subgroupOf (levi F n β)
  set Km : Subgroup (levi F n β) := (congruenceSubgroup F n m₀).subgroupOf (levi F n β)
  have hvK : v ∈ fixedVectors ρ Km := fun k hk => hm₀ k (Subgroup.mem_subgroupOf.1 hk)
  have : CompactSpace K₀ :=
    isCompact_iff_compactSpace.1 (isCompact_subgroupOf_levi (isCompact_integralGL F n))
  have hQ : Finite (K₀ ⧸ Km.subgroupOf K₀) := by
    refine Subgroup.quotient_finite_of_isOpen _ ?_
    rw [Subgroup.coe_subgroupOf]
    exact (isOpen_subgroupOf_levi (isOpen_congruenceSubgroup F n m₀)).preimage
      continuous_subtype_val
  have := Fintype.ofFinite (K₀ ⧸ Km.subgroupOf K₀)
  let R : Finset (levi F n β) :=
    Finset.univ.image fun q : K₀ ⧸ Km.subgroupOf K₀ => ((Quotient.out q : K₀) : levi F n β)
  have hR : ∀ k ∈ K₀, ∃ r ∈ R, ρ k v = ρ r v := by
    intro k hk
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk (⟨k, hk⟩ : K₀))), ?_⟩
    exact act_eq_of_mk_eq ρ hvK (a := ⟨k, hk⟩)
      (b := Quotient.out (QuotientGroup.mk (⟨k, hk⟩ : K₀) : K₀ ⧸ Km.subgroupOf K₀))
      (QuotientGroup.out_eq' _).symm
  set q := Representation.Coinvariants.mk (ρ.comp (leviUnipotent F n β γ).subtype)
  refine ⟨R.image fun r => q (ρ r v), ?_⟩
  set T := Submodule.span ℂ {x | ∃ m, ∃ s ∈ R.image fun r => q (ρ r v),
    x = leviJacquetRep h ρ m s}
  have hclaim : ∀ g : levi F n β, q (ρ g v) ∈ T := by
    intro g
    obtain ⟨qq, k, hk, hg⟩ := exists_leviPar_mul_integral h g
    obtain ⟨r, hr, hrv⟩ := hR k (Subgroup.mem_subgroupOf.2 hk)
    set pγ : blockUpper F n γ := ⟨qq, qq.2.2⟩
    set m := leviProj F n γ pγ
    have hn : ((pγ * (leviIncl m)⁻¹ : blockUpper F n γ) : GL (Fin n) F) ∈
        unipotentRadical F n γ := by
      rw [mem_unipotentRadical_iff_leviProj, map_mul, map_inv, leviProj_leviIncl, mul_inv_cancel]
    have hnβ : ((pγ * (leviIncl m)⁻¹ : blockUpper F n γ) : GL (Fin n) F) ∈ levi F n β := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, leviIncl_coe]
      exact (levi F n β).mul_mem qq.2.1 ((levi F n β).inv_mem (h.levi_le F m.2))
    set n' : levi F n β := ⟨_, hnβ⟩
    have hgeq : g = n' * h.leviIncl F m * k := by
      apply Subtype.ext
      simp only [n', Subgroup.coe_mul, Subgroup.coe_inv, leviIncl_coe, Refines.coe_leviIncl, hg]
      show (qq : GL (Fin n) F) * k = (qq : GL (Fin n) F) * (m : GL (Fin n) F)⁻¹ * m * k
      group
    have hn'v : ∀ x, q (ρ n' x) = q x := fun x =>
      Representation.Coinvariants.mk_self_apply (ρ.comp (leviUnipotent F n β γ).subtype)
        ⟨n', Subgroup.mem_subgroupOf.2 hn⟩ x
    have e1 : ρ g v = ρ n' (ρ (h.leviIncl F m) (ρ r v)) := by
      rw [hgeq, map_mul ρ, map_mul ρ, Module.End.mul_apply, Module.End.mul_apply, hrv]
    have e2 : q (ρ g v) = sqrtModularLeviPar F n β γ (h.leviToLeviPar F m) •
        leviJacquetRep h ρ m (q (ρ r v)) :=
      (congrArg q e1).trans ((hn'v _).trans (mk_leviIncl_apply ρ h m _))
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, q (ρ r v),
      Finset.mem_image_of_mem _ hr, rfl⟩)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  have hy : y ∈ Submodule.span ℂ (Set.range fun g : levi F n β => ρ g v) := by
    rw [hv]
    exact Submodule.mem_top
  have hmap : Submodule.map q (Submodule.span ℂ (Set.range fun g : levi F n β => ρ g v)) ≤ T := by
    rw [Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact hclaim g
  exact hmap ⟨y, hy, rfl⟩
end GroundTheory.Automorphic.Parabolic
