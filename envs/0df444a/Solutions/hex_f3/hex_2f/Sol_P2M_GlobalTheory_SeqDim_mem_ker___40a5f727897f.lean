-- Prove2me | solution 1 for P2M_GlobalTheory_SeqDim_mem_ker___40a5f727897f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:34.257271+00:00
-- url     : https://prove2.me/submissions/321045f0-7c56-4ad5-b250-5e96633df27a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRingsStatement
import Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_SeqDim_actVB_incl
import Theorems.hex_7d.hex_e5.Thm_GlobalTheory_SeqDim_cE_eq
import Theorems.hex_9d.hex_3d.Thm_GlobalTheory_SeqDim_cob_apply
import Theorems.hex_30.hex_49.Thm_GlobalTheory_SeqDim_incl_apply
import Theorems.hex_e5.hex_1f.Thm_GlobalTheory_SeqDim_mem_Dcris
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.SeqDim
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
theorem solution (hρ : ∀ x, Continuous fun g => ρ g x) (x : E PD ρ) :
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
