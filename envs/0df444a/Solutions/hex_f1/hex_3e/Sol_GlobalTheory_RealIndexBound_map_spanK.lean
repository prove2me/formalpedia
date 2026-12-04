-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.map_spanK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:27:14.380338+00:00
-- url     : https://prove2.me/submissions/0cb494f1-f76f-4b04-937b-cd9d9b79bf6d

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
namespace GlobalTheory.RealIndexBound
theorem _root_.solution (B : WeightFamilies.Prov D) {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K] [Algebra B.KO K] {m n : ℕ}
    (f : B.Cusp j w →ₗ[B.KO] (Fin m → K)) (z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j w) (t : Set (Fin m → K))
    (h1 : ∀ x, f x ∈ t ↔ x ∈ B.Mlat j w) (h2 : ∀ u ∈ t, u ∈ LinearMap.range f) :
    (spanK z (B.Mlat j w : Set _)).map ((f.liftBaseChange K ∘ₗ z.toLinearMap).restrictScalars (𝓞 K)) =
      Submodule.span (𝓞 K) t := by
  have e : ∀ x, (f.liftBaseChange K ∘ₗ z.toLinearMap) (z.symm (1 ⊗ₜ x)) = f x := fun x => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.liftBaseChange_tmul, one_smul]
  unfold spanK
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (e x).symm ▸ (h1 x).2 hx
  · intro hu
    obtain ⟨x, rfl⟩ := h2 u hu
    exact ⟨_, ⟨x, (h1 x).1 hu, rfl⟩, e x⟩
end GlobalTheory.RealIndexBound
