-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.compat_selAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:31:40.461552+00:00
-- url     : https://prove2.me/submissions/c68ebfc4-83d4-4d82-a46d-bbc54efa3d58

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_3b.hex_bf.Thm_GlobalTheory_SelmerLevel_Comp_compat_top
import Theorems.hex_b2.hex_cb.Thm_GlobalTheory_SelmerLevel_Comp_compat_H1ur
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_SelmerLevel_Comp_compat_Sel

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
open Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.GaloisCohomology
namespace GlobalTheory.SelmerLevel
theorem _root_.solution {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} [Fintype ι]
    {b : Module.Basis ι O O'} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A']
    [Module O' A'] (S : Comp b A A') [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul O A] [TopologicalSpace A'] [DiscreteTopology A']
    [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A'] {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] {ρ : Representation O (G F Ω) A} {ρ' : Representation O' (G F Ω) A'}
    (he : ∀ a g m, S.p a (ρ' g m) = ρ g (S.p a m)) (P : Places F Ω) (l : ℕ)
    (T : Set (HeightOneSpectrum (𝓞 F)))
    (L : ∀ v, Submodule O (H1 (ρ.comp (Dec (F := F) (P.1 v)).subtype)))
    (L' : ∀ v, Submodule O' (H1 (ρ'.comp (Dec (F := F) (P.1 v)).subtype)))
    (hL : ∀ v, ((l : ℕ) : 𝓞 F) ∈ v.asIdeal →
      (S.h1 (ρ := ρ.comp (Dec (F := F) (P.1 v)).subtype) (ρ' := ρ'.comp (Dec (F := F) (P.1 v)).subtype)
        (fun a g m => he a _ m)).Compat (L v) (L' v)) :
    (S.h1 he).Compat (SelAll ρ P (bkCond ρ P l T L)) (SelAll ρ' P (bkCond ρ' P l T L')) := by
  refine Comp.compat_Sel _ he _ _ _ _ fun v => ?_
  unfold bkCond
  split_ifs with h1 h2
  · exact hL v h1
  · exact Comp.compat_top _
  · exact S.compat_H1ur _ _
end GlobalTheory.SelmerLevel
