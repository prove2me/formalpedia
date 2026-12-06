-- Prove2me | solution 1 for GlobalTheory.T.adm7_elementDenominator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:15:29.888725+00:00
-- url     : https://prove2.me/submissions/5f71aea4-41fd-4a82-a4a3-9345fe50f403

import Mathlib
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_72.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7Statement
import Theorems.hex_e8.hex_5c.Thm_GlobalTheory_CobCrisLift_coboundary_lift
import Theorems.hex_b1.hex_bd.Thm_GlobalTheory_FundDel_connecting_cocycle
import Theorems.hex_11.hex_12.Thm_GlobalTheory_FundSeq_tensor_fundamental_sequence
import Theorems.hex_0e.hex_e0.Thm_GlobalTheory_H1fGeneratorBoundAlt_exists_generators
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_bloch_kato_cocycles
import Theorems.hex_68.hex_a3.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_lattice
import Theorems.hex_73.hex_ed.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_le_of_injective
import Theorems.hex_6d.hex_06.Thm_GlobalTheory_H1fGeneratorBoundAlt_h0_mod_uniformizer_le_rank
import Theorems.hex_c8.hex_b4.Thm_GlobalTheory_H1fGeneratorBoundAlt_ker_classT
import Theorems.hex_cf.hex_67.Thm_GlobalTheory_H1fGeneratorBoundAlt_ker_redMap_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_H1fGeneratorBoundAlt_range_classT
import Theorems.hex_42.hex_88.Thm_GlobalTheory_H1fGeneratorsAlt_finite_Z1fT_of
import Theorems.hex_06.hex_9a.Thm_GlobalTheory_H1fGeneratorsAlt_finite_Z1f_of_H1fV
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaloisLatticeModuleActions_finite_latMod
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_48.hex_34.Thm_GlobalTheory_Per_FontaineTied_fontCore_all_of_tied
import Theorems.hex_40.hex_0d.Thm_GlobalTheory_SeqDim_Dcris_inf_range
import Theorems.hex_b7.hex_2f.Thm_GlobalTheory_SeqDim_Dcris_le_E
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_SeqDim_actVB_incl
import Theorems.hex_7d.hex_e5.Thm_GlobalTheory_SeqDim_cE_eq
import Theorems.hex_9d.hex_3d.Thm_GlobalTheory_SeqDim_cob_apply
import Theorems.hex_30.hex_49.Thm_GlobalTheory_SeqDim_incl_apply
import Theorems.hex_63.hex_71.Thm_GlobalTheory_SeqDim_incl_mem_E
import Theorems.hex_e5.hex_1f.Thm_GlobalTheory_SeqDim_mem_Dcris
import Theorems.hex_c7.hex_79.Thm_GlobalTheory_T_fontaine_bounds_crystalline_deRham_concrete_rings
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_blochKatoDim_of_bkADim_of_fontCore
import Theorems.hex_a5.hex_2a.Thm_P2M_GlobalTheory_SeqDim__VB_incl_708e7d6f77ec
import Theorems.hex_6e.hex_33.Thm_P2M_GlobalTheory_SeqDim__V_incl_mem_c21ebdf139dc
import Theorems.hex_3e.hex_da.Thm_P2M_GlobalTheory_SeqDim___surjective_a2169a76f643
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
include PD
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
include PD
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
theorem mem_ker_Θ (hρ : ∀ x, Continuous fun g => ρ g x) (x : E PD ρ) :
    x ∈ LinearMap.ker (Θ PD ρ) ↔ (x : V ⊗[Qp] B) ∈ Dcris PD ρ ⊔ LinearMap.range (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) := by
  rw [LinearMap.mem_ker, Θ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨v, hv⟩
    rw [Submodule.mem_sup]
    refine ⟨(x : V ⊗[Qp] B) - v ⊗ₜ[Qp] (1 : B), ?_, v ⊗ₜ[Qp] (1 : B), ⟨v, rfl⟩, sub_add_cancel _ _⟩
    rw [mem_Dcris]
    intro g
    have h1 := cE_spec PD ρ x g
    rw [← hv, cob_apply, sub_tmul] at h1
    rw [map_sub, actVB_incl]
    rw [← sub_eq_zero]
    have : actVB PD ρ g (x : V ⊗[Qp] B) - ρ g v ⊗ₜ[Qp] (1 : B) - ((x : V ⊗[Qp] B) - v ⊗ₜ[Qp] (1 : B)) =
        (actVB PD ρ g (x : V ⊗[Qp] B) - x) - (ρ g v ⊗ₜ[Qp] (1 : B) - v ⊗ₜ[Qp] (1 : B)) := by abel
    rw [this, ← h1, sub_self]
  · intro hx
    obtain ⟨d, hd, w, ⟨v, rfl⟩, hdw⟩ := Submodule.mem_sup.1 hx
    refine ⟨v, ?_⟩
    symm
    apply cE_eq
    intro g
    rw [cob_apply, sub_tmul, ← hdw, map_add, (mem_Dcris PD ρ d).1 hd g, incl_apply, actVB_incl]
    abel
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
section abelian₂
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
end abelian₂
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
section abelian₂
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
theorem mem_ker_Λ (hρ : ∀ x, Continuous fun g => ρ g x)
    (hker : ∀ x : V ⊗[Qp] B, φVB PD (LL := LL) (V := V) x = x →
      ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) 0 → ∃ v : V, x = v ⊗ₜ[Qp] (1 : B))
    (x : E PD ρ) :
    x ∈ LinearMap.ker (Λ PD ρ hinj) ↔ (x : V ⊗[Qp] B) ∈ LinearMap.range (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) := by
  rw [LinearMap.mem_ker, Λ, LinearMap.prod_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (x : V ⊗[Qp] B) - φVB PD (LL := LL) (V := V) x = 0 := congrArg Subtype.val h1
    have h2' := (Submodule.Quotient.mk_eq_zero _).1 h2
    rw [Submodule.mem_comap] at h2'
    obtain ⟨v, hv⟩ := hker x (sub_eq_zero.1 h1').symm (by
      have := (FilV PD (LL := LL) (V := V) 0).add_mem (dE_spec PD ρ hinj x) h2'
      simpa using this)
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, hv⟩
    rw [incl_apply] at hv
    constructor
    · apply Subtype.ext
      change (x : V ⊗[Qp] B) - φVB PD (LL := LL) (V := V) x = 0
      rw [← hv, φVB_incl, sub_self]
    · apply (Submodule.Quotient.mk_eq_zero _).2
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      have h := (FilV PD (LL := LL) (V := V) 0).sub_mem (ιV_incl_mem PD (LL := LL) v) (dE_spec PD ρ hinj x)
      rw [← hv] at h
      simpa using h
end abelian₂
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
section abelian₂
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
theorem Λ_surjective
    (hdel : ∀ d₁ ∈ Dcris PD ρ, ∀ d₂ ∈ DdR PD ρ, ∃ (x : V ⊗[Qp] B) (y : V ⊗[Qp] BdR) (c : G → V),
      y ∈ FilV PD (LL := LL) (V := V) 0 ∧ x - φVB PD (LL := LL) (V := V) x = d₁ ∧
      ιV PD (LL := LL) (V := V) x - y = d₂ ∧ c ∈ finiteCocycles PD ρ ∧ ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) :
    Function.Surjective (Λ PD ρ hinj) := by
  rintro ⟨d₁, q⟩
  obtain ⟨d₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, y, c, hy, h1, h2, hc, hcx⟩ := hdel d₁ d₁.2 d₂ d₂.2
  refine ⟨⟨x, c, hc, hcx⟩, ?_⟩
  rw [Λ, LinearMap.prod_apply]
  refine Prod.ext (Subtype.ext h1) ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply]
  have h := (FilV PD (LL := LL) (V := V) 0).sub_mem hy (dE_spec PD ρ hinj ⟨x, c, hc, hcx⟩)
  convert h using 1
  simp only [Submodule.coe_sub, ← h2]
  abel
end abelian₂
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
theorem H1f_dim_formula [FiniteDimensional LL V]
    (hρ : ∀ x, Continuous fun g => ρ g x)
    (hker : ∀ x : V ⊗[Qp] B, φVB PD (LL := LL) (V := V) x = x →
      ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) 0 → ∃ v : V, x = v ⊗ₜ[Qp] (1 : B))
    (hdel : ∀ d₁ ∈ Dcris PD ρ, ∀ d₂ ∈ DdR PD ρ, ∃ (x : V ⊗[Qp] B) (y : V ⊗[Qp] BdR) (c : G → V),
      y ∈ FilV PD (LL := LL) (V := V) 0 ∧ x - φVB PD (LL := LL) (V := V) x = d₁ ∧
      ιV PD (LL := LL) (V := V) x - y = d₂ ∧ c ∈ finiteCocycles PD ρ ∧ ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x)
    (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
    (hC : Module.Finite LL (Dcris PD ρ)) (hD : Module.Finite LL (DdR PD ρ)) :
    Module.Finite LL (FiniteCohomology PD ρ) ∧
      (finrank LL (FiniteCohomology PD ρ) : ℤ) = finrank LL ↥(H0V ρ) +
        ((finrank LL ↥(DdR PD ρ) : ℤ) - finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0)) := by
  classical
  have hinc : Function.Injective (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) := incl_injective PD
  set R := LinearMap.range (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) with hR
  have hRE : R ≤ E PD ρ := by
    rintro _ ⟨v, rfl⟩
    exact incl_mem_E PD ρ hρ v
  have hRfr : finrank LL R = finrank LL V := LinearMap.finrank_range_of_inj hinc
  haveI : Module.Finite LL R := Module.Finite.range _
  have hkerΛ : LinearMap.ker (Λ PD ρ hinj) = R.comap (E PD ρ).subtype := by
    ext x
    rw [mem_ker_Λ PD ρ hinj hρ hker x]
    rfl
  have ekΛ : LinearMap.ker (Λ PD ρ hinj) ≃ₗ[LL] R :=
    (LinearEquiv.ofEq _ _ hkerΛ).trans (Submodule.comapSubtypeEquivOfLe hRE)
  haveI : Module.Finite LL (LinearMap.ker (Λ PD ρ hinj)) := Module.Finite.equiv ekΛ.symm
  haveI : Module.Finite LL (E PD ρ) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (Λ PD ρ hinj) ?_ ?_
    · exact IsNoetherian.noetherian _
    · rw [top_inf_eq]
      exact Module.Finite.iff_fg.mp inferInstance
  set S := Dcris PD ρ ⊔ R with hS
  have hSE : S ≤ E PD ρ := sup_le (Dcris_le_E PD ρ) hRE
  have hkerΘ : LinearMap.ker (Θ PD ρ) = S.comap (E PD ρ).subtype := by
    ext x
    rw [mem_ker_Θ PD ρ hρ x]
    rfl
  have frkerΘ : finrank LL (LinearMap.ker (Θ PD ρ)) = finrank LL S :=
    ((LinearEquiv.ofEq _ _ hkerΘ).trans (Submodule.comapSubtypeEquivOfLe hSE)).finrank_eq
  haveI : Module.Finite LL (FiniteCohomology PD ρ) := Module.Finite.of_surjective _ (Θ_surjective PD ρ)
  have ha := LinearMap.finrank_range_add_finrank_ker (Θ PD ρ)
  rw [LinearMap.range_eq_top.2 (Θ_surjective PD ρ), finrank_top, frkerΘ] at ha
  have hb := Submodule.finrank_sup_add_finrank_inf_eq (Dcris PD ρ) R
  rw [← hS, Dcris_inf_range PD ρ, ← (Submodule.equivMapOfInjective _ hinc _).finrank_eq, hRfr] at hb
  have hc := LinearMap.finrank_range_add_finrank_ker (Λ PD ρ hinj)
  rw [LinearMap.range_eq_top.2 (Λ_surjective PD ρ hinj hdel), finrank_top, Module.finrank_prod,
    ekΛ.finrank_eq, hRfr] at hc
  have hd := Submodule.finrank_quotient_add_finrank (F0 PD ρ)
  have he : finrank LL (F0 PD ρ) = finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) := by
    rw [← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  refine ⟨inferInstance, ?_⟩
  rw [← he, ← hd]
  push_cast
  omega
end Gen
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
theorem h1f_finrank : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI →
    ∀ (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O]
      [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ A : GRep ↥(GK K) ℚ_[l] LL O, IsDR (P.PD K) A.ρ →
      Module.Finite LL (FiniteCohomology (P.PD K) A.ρ) ∧
        (finrank LL (FiniteCohomology (P.PD K) A.ρ) : ℤ) = finrank LL ↥(H0V A.ρ) +
          ((finrank LL ↥(DdR (P.PD K) A.ρ) : ℤ) -
            finrank LL ↥(DdR (P.PD K) A.ρ ⊓ FilV (P.PD K) (LL := LL) (V := A.V) 0)) := by
  intro l _ P AI hT K LL _ _ _ O _ _ hO A hdr
  have hfs := GlobalTheory.FundSeq.tensor_fundamental_sequence l P AI hT K LL A.V
  have hfont := GlobalTheory.T.fontaine_bounds_crystalline_deRham_concrete_rings l P AI hT K LL O hO A
  exact H1f_dim_formula (P.PD K) A.ρ A.cont hfs.2
    (fun d₁ h₁ d₂ h₂ => GlobalTheory.FundDel.connecting_cocycle l P AI hT K LL O hO A d₁ h₁ d₂ h₂)
    (GlobalTheory.CobCrisLift.coboundary_lift l P AI hT K LL O hO A hdr) hfont.1.1 hfont.2.1.1
end GlobalTheory.SeqDim
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.BlochKatoTied
theorem blochKatoDim_of_tied : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied l P AI → ∀ (K LL : FinExt l) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)],
    BlochKatoDim (P.PD K) ↥LL.1 := by
  intro l _ P AI hT K LL _
  refine GlobalTheory.blochKatoDim_of_bkADim_of_fontCore l P K LL ?_
    (GlobalTheory.Per.FontaineTied.fontCore_all_of_tied l P AI hT K)
    (GlobalTheory.LocalIntegers.good_integers l LL).1
  intro LL' _ _ _ O _ _ hO A hdr
  exact (GlobalTheory.SeqDim.h1f_finrank l P AI hT K LL' O hO A hdr).2
end GlobalTheory.BlochKatoTied
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.blochKatoDimensionFormula_concretePeriodRings : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)], BlochKatoDim (P.PD K) ↥LL.1 := by
  first | exact @GlobalTheory.BlochKatoTied.blochKatoDim_of_tied | exact GlobalTheory.BlochKatoTied.blochKatoDim_of_tied | (intros; apply GlobalTheory.BlochKatoTied.blochKatoDim_of_tied <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.H1fGeneratorsAlt
section Cohomology
open GlobalTheory.H1fGeneratorBoundAlt GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {ρ : Representation LL G V}
    [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul LL V]
    {O : Type} [CommRing O] [Algebra O LL] [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O LL] [Module O V] [IsScalarTower O LL V]
theorem exists_generators_H1fT' [FiniteDimensional LL V] (L : Lattice (O := O) ρ)
    (hρ : ∀ x, Continuous fun g => ρ g x) [Module.Finite LL (FiniteCohomology PD ρ)]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ m : ℕ, GeneratedByAtMost (latticeFiniteCohomology PD L) m ∧
      m + finrank LL ↥(H0V ρ) ≤ finrank LL (FiniteCohomology PD ρ) + h0ModResidueDim L ϖ := by
  classical
  haveI hI : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  letI : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  haveI := L.free
  haveI : Module.Finite O ↥L.T := Module.Finite.iff_fg.2 L.fg
  haveI := finite_Z1f_of_H1fV PD hρ
  haveI := finite_Z1fT_of PD L
  haveI : Module.IsTorsionFree O LL := inferInstance
  haveI : Module.IsTorsionFree O V := Module.IsTorsionFree.trans LL
  haveI : Module.Free O ↥(latticeFiniteCocycles PD L) := inferInstance
  obtain ⟨m, z, hz, hm⟩ := exists_generators (Ideal.span {ϖ}) (cobT PD L hρ)
  refine ⟨m, ⟨Finset.univ.image fun i => classT PD L (z i), ?_, ?_⟩, ?_⟩
  · have := congrArg (Submodule.map (classT PD L)) hz
    rw [Submodule.map_sup, ← ker_classT, Submodule.map_top, range_classT,
      (Submodule.map_le_iff_le_comap.2 le_rfl : (LinearMap.ker (classT PD L)).map (classT PD L) ≤ ⊥).antisymm bot_le,
      sup_bot_eq, Submodule.map_span, ← Set.range_comp] at this
    rw [← this, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  · simpa using Finset.card_image_le (s := Finset.univ) (f := fun i => classT PD L (z i))
  · haveI := finite_latMod L (Ideal.span {ϖ})
    have h1 := Submodule.finrank_mono (ker_redMap_le PD L hρ (Ideal.span {ϖ}))
    have h2 := finrank_bloch_kato_cocycles PD hρ
    have h3 := finrank_lattice L
    have h4 : finrank O ↥(latticeFiniteCocycles PD L) ≤ finrank LL ↥(finiteCocycles PD ρ) :=
      finrank_le_of_injective (W := ↥(finiteCocycles PD ρ))
        { toFun := fun c => ⟨c, c.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } fun _ _ h =>
          Subtype.ext (congrArg (fun c : ↥(finiteCocycles PD ρ) => (c : G → V)) h)
    have h5 : finrank (O ⧸ Ideal.span {ϖ}) ↥(LinearMap.ker (redMap (Ideal.span {ϖ}) (cobT PD L hρ))) ≤
      h0ModResidueDim L ϖ := h1
    omega
end Cohomology
end GlobalTheory.H1fGeneratorsAlt
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.H1fGeneratorsAlt
open GlobalTheory.H1fGeneratorBoundAlt GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions
theorem h1fT_generators : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ T : LocLat ↥(GK K) ℚ_[l] LL O, IsDR (P.PD K) T.ρ → ∃ s : Finset (LatticeCohomology T.L), Submodule.span O (s : Set (LatticeCohomology T.L)) = latticeFiniteCohomology (P.PD K) T.L ∧ s.card + finrank LL ↥(H0V T.ρ) ≤ finrank LL (FiniteCohomology (P.PD K) T.ρ) + finrank LL T.V := by
  intro l _ P AI hTied K LL _ _ _ O _ _ hO T hDR
  have hH1f := (GlobalTheory.SeqDim.h1f_finrank l P AI hTied K LL O hO (toGRep T) hDR).1
  obtain ⟨⟨hD, hDVR, hF⟩, -⟩ := hO
  haveI : IsTopologicalAddGroup T.V := IsModuleTopology.topologicalAddGroup LL T.V
  haveI : Module.Finite LL (FiniteCohomology (P.PD K) T.ρ) := hH1f
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, ⟨s, hs, hc⟩, hm⟩ := exists_generators_H1fT' (P.PD K) T.L T.cont hϖ
  have h5 := h0_mod_uniformizer_le_rank T.L hϖ
  have h3 := finrank_lattice T.L
  exact ⟨s, hs, by omega⟩
end GlobalTheory.H1fGeneratorsAlt
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.h1fT_span_card_bound : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ T : LocLat ↥(GK K) ℚ_[l] LL O, IsDR (P.PD K) T.ρ → ∃ s : Finset (LatticeCohomology T.L), Submodule.span O (s : Set (LatticeCohomology T.L)) = latticeFiniteCohomology (P.PD K) T.L ∧ s.card + finrank LL ↥(H0V T.ρ) ≤ finrank LL (FiniteCohomology (P.PD K) T.ρ) + finrank LL T.V := by
  first | exact @GlobalTheory.H1fGeneratorsAlt.h1fT_generators | exact GlobalTheory.H1fGeneratorsAlt.h1fT_generators | (intros; apply GlobalTheory.H1fGeneratorsAlt.h1fT_generators <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.H1fGeneration
set_option maxHeartbeats 1000000
theorem h1fGen_tied : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) [IsTopologicalAddGroup T.V], FiniteCohomologyGeneratorsBound (P.PD K) T.L := by
  intro l _ P AI hT K LL _ T _ hG hC hcont
  have hO := (GlobalTheory.LocalIntegers.good_integers l LL).1
  have hDR := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l P AI hT K LL T.V T.ρ hC).1
  obtain ⟨s, hs, hcard⟩ := GlobalTheory.T.h1fT_span_card_bound l P AI hT K (↥LL.1) (↥(OL LL)) hO T hDR
  have hBK := GlobalTheory.T.blochKatoDimensionFormula_concretePeriodRings l P AI hT K LL hG.1 T.V T.ρ hcont hC
  refine ⟨s, hs, ?_⟩
  have h0 : (0 : ℤ) ≤ (finrank ↥LL.1 ↥(H0V T.ρ) : ℤ) := by positivity
  have hc : ((s.card + finrank ↥LL.1 ↥(H0V T.ρ) : ℕ) : ℤ) ≤ ((finrank ↥LL.1 (FiniteCohomology (P.PD K) T.ρ) + finrank ↥LL.1 T.V : ℕ) : ℤ) := by
    exact_mod_cast hcard
  push_cast at hc
  linarith
end GlobalTheory.H1fGeneration
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.h1f_generated_lattice : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) [IsTopologicalAddGroup T.V], FiniteCohomologyGeneratorsBound (P.PD K) T.L := by
  first | exact @GlobalTheory.H1fGeneration.h1fGen_tied | exact GlobalTheory.H1fGeneration.h1fGen_tied | (intros; apply GlobalTheory.H1fGeneration.h1fGen_tied <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory
theorem elementDenominator_adm7 : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm7 D := by
  intro D l _ _ K LL _ T _
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  exact @GlobalTheory.T.h1f_generated_lattice l _ (D.loc l) (D.locA l) (D.locT l) K LL (Fintype.ofFinite _) T _
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm7 D := by
  first | exact @GlobalTheory.elementDenominator_adm7 | exact GlobalTheory.elementDenominator_adm7 | (intros; apply GlobalTheory.elementDenominator_adm7 <;> assumption)
