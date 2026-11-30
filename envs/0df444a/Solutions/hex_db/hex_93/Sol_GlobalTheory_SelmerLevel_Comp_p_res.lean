-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.Comp.p_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:13:25.210881+00:00
-- url     : https://prove2.me/submissions/a60b2f7e-ed79-4beb-8fee-1cb64f88f03c

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} [Fintype ι]
  (b : Module.Basis ι O O')
variable {b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
open GlobalTheory.SelmerLevel.Comp
variable (S : Comp b A A')
variable {S}
variable (S)
variable [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Representation O Γ A} {ρ' : Representation O' Γ A'}
  (he : ∀ a g m, S.p a (ρ' g m) = ρ g (S.p a m))
include he
namespace GlobalTheory.SelmerLevel.Comp
theorem _root_.solution {Δ : Type} [Group Δ] [TopologicalSpace Δ] (φ : Δ →* Γ) (hφ : Continuous φ) (a : ι)
    (x : H1 ρ') :
    (S.h1 (ρ := ρ.comp φ) (ρ' := ρ'.comp φ) (fun a g m => he a (φ g) m)).p a (resH1 ρ' φ hφ x) =
      resH1 ρ φ hφ ((S.h1 he).p a x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl
end GlobalTheory.SelmerLevel.Comp
