-- Prove2me | Theorems.hex_05.hex_f8.Thm_GlobalTheory_SelmerLevel_Comp_compat_Sel
-- name    : GlobalTheory.SelmerLevel.Comp.compat_Sel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:15:06.921405+00:00
-- url     : https://prove2.me/theorems/05f8bb4f-7f19-4f65-af00-745f2a49bdbb
-- title:
--   Comp: compat Sel
-- statement:
--   The Comp construction uses the compat Sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L208-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L208-L215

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

theorem GlobalTheory.SelmerLevel.Comp.compat_Sel {I : Type} {Δ : I → Type} [∀ i, Group (Δ i)] [∀ i, TopologicalSpace (Δ i)]
    (φ : ∀ i, Δ i →* Γ) (hφ : ∀ i, Continuous (φ i)) (L : LocCond ρ φ) (L' : LocCond ρ' φ)
    (hL : ∀ i, (S.h1 (ρ := ρ.comp (φ i)) (ρ' := ρ'.comp (φ i))
      (fun a g m => he a (φ i g) m)).Compat (L i) (L' i)) :
    (S.h1 he).Compat (Sel ρ φ hφ L) (Sel ρ' φ hφ L') := by sorry
