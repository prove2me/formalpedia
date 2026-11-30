-- Prove2me | solution 1 for Formalism.BasicNotions.SkeletonIndexLemmas.locLen_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:33:50.805241+00:00
-- url     : https://prove2.me/submissions/57fc38fc-2868-4bdb-bd0d-5e455d8d380c

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_70.hex_e1.Thm_P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace Formalism.BasicNotions.SkeletonIndexLemmas
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V') (hf : Function.Injective f)
    (A C : Submodule (𝓞 K) V) :
    locLen w.asIdeal (A.map (f.restrictScalars (𝓞 K))) (C.map (f.restrictScalars (𝓞 K))) = locLen w.asIdeal A C := by
  unfold locLen
  rw [localization_map₂, localization_map₂]
  congr 1
  refine (LinearEquiv.length_eq (Submodule.Quotient.equiv _ _
    (Submodule.equivMapOfInjective (f.restrictScalars (𝓞 K)) hf (localization₂ w.asIdeal A)) ?_)).symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    have hxz : z = x := hf (hzy.trans hxy.symm)
    subst hxz
    exact ⟨⟨z, hx⟩, hz, Subtype.ext hzy⟩
end Formalism.BasicNotions.SkeletonIndexLemmas
