-- Prove2me | solution 1 for GlobalTheory.SeqDim.H1f_dim_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:19.280761+00:00
-- url     : https://prove2.me/submissions/6454849d-471a-4aed-b7e6-fd43d3542f6b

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
import Theorems.hex_b7.hex_2f.Thm_GlobalTheory_SeqDim_Dcris_le_E
import Theorems.hex_63.hex_71.Thm_GlobalTheory_SeqDim_incl_mem_E
import Theorems.hex_3e.hex_da.Thm_P2M_GlobalTheory_SeqDim___surjective_a2169a76f643
import Theorems.hex_f3.hex_2f.Thm_P2M_GlobalTheory_SeqDim_mem_ker___40a5f727897f
import Theorems.hex_6b.hex_02.Thm_P2M_GlobalTheory_SeqDim_mem_ker___c9e975ed0888
import Theorems.hex_dd.hex_44.Thm_P2M_GlobalTheory_SeqDim___surjective_0a48c24e889b
import Theorems.hex_40.hex_0d.Thm_GlobalTheory_SeqDim_Dcris_inf_range
import Theorems.hex_81.hex_48.Thm_GlobalTheory_CoeffBC_IsCoord_finrank_eq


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
namespace GlobalTheory.SeqDim
theorem _root_.solution [FiniteDimensional LL V]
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
end GlobalTheory.SeqDim
