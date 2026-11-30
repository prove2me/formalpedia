-- Prove2me | Theorems.hex_25.hex_b9.Thm_GlobalTheory_LocGL_algebraMap_intertwiningMap_bijective_of_isSmooth
-- name    : GlobalTheory.LocGL.algebraMap_intertwiningMap_bijective_of_isSmooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:57:06.58654+00:00
-- url     : https://prove2.me/theorems/25b906b5-c2df-5092-ba1e-a5ea5d903c48
-- title:
--   Loc GL: algebra Map intertwining Map bijective of is Smooth
-- statement:
--   The Loc GL construction uses the algebra Map intertwining Map bijective of is Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapIntertwiningMapBijectiveOfIsSmooth.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapIntertwiningMapBijectiveOfIsSmooth.lean#L67-L73

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_54.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentResolvent
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Polynomial Cardinal
open GlobalTheory GlobalTheory.LocGL
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G]

theorem GlobalTheory.LocGL.algebraMap_intertwiningMap_bijective_of_isSmooth {π : Representation ℂ G V} (hs : IsSmooth π)
    (hi : π.IsIrreducible) : Function.Bijective (algebraMap ℂ (π.IntertwiningMap π)) := by sorry
