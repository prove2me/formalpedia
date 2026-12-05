-- Prove2me | solution 1 for GlobalTheory.T.automorphic_cusp_forms_hermitianSpaceSignTwist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:05.840236+00:00
-- url     : https://prove2.me/submissions/83b8c884-50fd-42fd-9cec-0b675fa7499b

import Mathlib
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_bd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwistStatement
import Theorems.hex_54.hex_4a.Thm_GlobalTheory_SgnFun_foldr_rder_sgn_true
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_SgnFun_gelf_sgn_true
import Theorems.hex_e8.hex_2e.Thm_GlobalTheory_SgnFun_isAutFun_sgn_true
import Theorems.hex_08.hex_8c.Thm_GlobalTheory_SgnFun_isCuspFun_sgn_true
import Theorems.hex_89.hex_58.Thm_GlobalTheory_SgnFun_normInf_sgn_true
import Theorems.hex_3e.hex_ff.Thm_GlobalTheory_SgnFun_prod_sgn_true
import Theorems.hex_a8.hex_46.Thm_GlobalTheory_T_signedUnitaryGroup_compat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem isAutFunSm_sgn_true (hL : SgnLaw θ true V) (φ : GA D V → ℂ) :
    IsAutFunSm θ (sgn true V) (fun g => φ (ofSgn true V g)) ↔ IsAutFunSm θ V φ := by
  let Le : (GA D V → ℂ) ≃ₗ[ℂ] (GA D (sgn true V) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (ofSgn true V).toEquiv
  have hg : ∀ τ k f, gelf θ (sgn true V) τ k (Le f) = Le (gelf θ V τ k f) := fun τ k f => gelf_sgn_true hL τ k f
  constructor
  · rintro ⟨hA, hs, ⟨W, hW, hφ, hcl⟩, ⟨N, hN⟩⟩
    refine ⟨(isAutFun_sgn_true hL φ).1 hA, ?_, ⟨W.map Le.symm.toLinearMap, ?_, ?_, ?_⟩, ⟨N, ?_⟩⟩
    · intro k τs Xs hX g
      have h := hs k τs Xs (fun i => by rw [hL.lie]; exact hX i) ((ofSgn true V).symm g)
      simpa only [prod_sgn_true hL, MulEquiv.apply_symm_apply] using h
    · haveI := hW
      exact Module.Finite.map W _
    · exact Submodule.mem_map.2 ⟨Le φ, hφ, Le.symm_apply_apply φ⟩
    · rintro τ k f ⟨f', hf', rfl⟩
      refine Submodule.mem_map.2 ⟨gelf θ (sgn true V) τ k f', hcl τ k f' hf', ?_⟩
      have e1 : gelf θ (sgn true V) τ k f' = Le (gelf θ V τ k (Le.symm f')) := by
        rw [← hg, Le.apply_symm_apply]
      show Le.symm (gelf θ (sgn true V) τ k f') = gelf θ V τ k (Le.symm f')
      rw [e1, Le.symm_apply_apply]
    · intro l hl x
      obtain ⟨C, hC⟩ := hN l (fun p hp => by rw [hL.lie]; exact hl p hp) ((ofSgn true V).symm x)
      refine ⟨C, fun g hg => ?_⟩
      have h := hC ((ofSgn true V).symm g) ((hL.inf _).2 (by simpa using hg))
      rw [foldr_rder_sgn_true hL l φ, normInf_sgn_true] at h
      simpa only [map_mul, MulEquiv.apply_symm_apply] using h
  · rintro ⟨hA, hs, ⟨W, hW, hφ, hcl⟩, ⟨N, hN⟩⟩
    refine ⟨(isAutFun_sgn_true hL φ).2 hA, ?_, ⟨W.map Le.toLinearMap, ?_, ?_, ?_⟩, ⟨N, ?_⟩⟩
    · intro k τs Xs hX g
      have h := hs k τs Xs (fun i => by rw [← hL.lie]; exact hX i) (ofSgn true V g)
      simpa only [prod_sgn_true hL] using h
    · haveI := hW
      exact Module.Finite.map W _
    · exact Submodule.mem_map.2 ⟨φ, hφ, rfl⟩
    · rintro τ k f ⟨f', hf', rfl⟩
      exact Submodule.mem_map.2 ⟨gelf θ V τ k f', hcl τ k f' hf', (hg τ k f').symm⟩
    · intro l hl x
      obtain ⟨C, hC⟩ := hN l (fun p hp => by rw [← hL.lie]; exact hl p hp) (ofSgn true V x)
      refine ⟨C, fun g hg => ?_⟩
      have h := hC (ofSgn true V g) ((hL.inf g).1 hg)
      rw [foldr_rder_sgn_true hL l φ, normInf_sgn_true]
      simpa only [map_mul] using h
end GlobalTheory.SgnFun
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory.SgnFun
theorem GlobalTheory.sgn_fun_cusp : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (ε : Bool) (V : HSp D) (φ : GA D V → ℂ),
    (IsAutFunSm θ (sgn ε V) (fun g => φ (ofSgn ε V g)) ↔ IsAutFunSm θ V φ) ∧
      (IsCuspFun (sgn ε V) (fun g => φ (ofSgn ε V g)) ↔ IsCuspFun V φ) := by
  intro D θ hθ ε V φ
  cases ε
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · have hL := GlobalTheory.T.signedUnitaryGroup_compat D θ hθ true V
    exact ⟨isAutFunSm_sgn_true hL φ, isCuspFun_sgn_true hL φ⟩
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (ε : Bool) (V : HSp D) (φ : GA D V → ℂ), (IsAutFunSm θ (sgn ε V) (fun g => φ (ofSgn ε V g)) ↔ IsAutFunSm θ V φ) ∧ (IsCuspFun (sgn ε V) (fun g => φ (ofSgn ε V g)) ↔ IsCuspFun V φ) := by
  first | exact @GlobalTheory.sgn_fun_cusp | exact GlobalTheory.sgn_fun_cusp | (intros; apply GlobalTheory.sgn_fun_cusp <;> assumption)
