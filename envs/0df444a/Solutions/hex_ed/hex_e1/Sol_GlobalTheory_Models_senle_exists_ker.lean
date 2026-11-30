-- Prove2me | solution 1 for GlobalTheory.Models.senle_exists_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:31.300232+00:00
-- url     : https://prove2.me/submissions/c67ddb36-e105-4b41-b781-100a71641ea1

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityAdditiveExactSequenceStatement
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicitySubquotientLatticeLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e6.hex_d3.Thm_GlobalTheory_Models_exists_ob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models
namespace GlobalTheory.Models
theorem _root_.solution {k G : Type} [Field k] [Group G] (A B : Ob k G)
    (p : (Fin A.m → k) →ₗ[k] (Fin B.m → k)) (hp : IsHom A B p) :
    ∃ (C : Ob k G) (s : (Fin C.m → k) →ₗ[k] (Fin A.m → k)),
      IsHom C A s ∧ Function.Injective s ∧ Function.Exact s p := by
  have hle : ∀ g, LinearMap.ker p ≤ (LinearMap.ker p).comap (A.ρ g) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx
    simp only [Submodule.mem_comap, LinearMap.mem_ker]
    rw [hp g x, hx, map_zero]
  obtain ⟨C, e, he⟩ := exists_ob (A.ρ.subrepresentation (LinearMap.ker p) hle)
  refine ⟨C, (LinearMap.ker p).subtype ∘ₗ e.symm.toLinearMap, fun g x => ?_,
    (Submodule.injective_subtype _).comp e.symm.injective, fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]
    rfl
  · constructor
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
    · rintro ⟨x, rfl⟩
      exact (e.symm x).2
end GlobalTheory.Models
