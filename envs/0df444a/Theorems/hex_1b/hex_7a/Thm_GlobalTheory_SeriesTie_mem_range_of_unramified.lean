-- Prove2me | Theorems.hex_1b.hex_7a.Thm_GlobalTheory_SeriesTie_mem_range_of_unramified
-- name    : GlobalTheory.SeriesTie.mem_range_of_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:55.439491+00:00
-- url     : https://prove2.me/theorems/1b7a04e5-4fd9-5876-887c-971120028077
-- title:
--   Series Tie: mem range of unramified
-- statement:
--   The Series Tie construction uses the mem range of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyAlgHomOfIsIntegral.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyAlgHomOfIsIntegral.lean#L78-L95

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SeriesTie.mem_range_of_unramified (l : ℕ) (O K k L : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [IsAlgClosed (IsLocalRing.ResidueField O)] [Field K] [Algebra O K]
    [IsFractionRing O K] [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [Normal k L] (ι : k →+* K)
    (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hu : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (l : 𝓞 L) ∈ P → Algebra.IsUnramifiedAt (𝓞 k) P) (e : K →+* ℂ) (σ : L →+* ℂ)
    (h : ∀ a, σ (algebraMap k L a) = e (ι a)) (x : L) : ∃ y, e y = σ x := by sorry
