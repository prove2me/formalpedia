-- Prove2me | Theorems.hex_2f.hex_75.Thm_GlobalTheory_CoeffRational_exists_pair
-- name    : GlobalTheory.CoeffRational.exists_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:00:19.019482+00:00
-- url     : https://prove2.me/theorems/2f75edbd-6b3c-5cd8-92ba-56c75095d641
-- title:
--   Coeff Rational: exists pair
-- statement:
--   The Coeff Rational construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffRational.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffRational.lean#L33-L56

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoeffRational
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CoeffRational.exists_pair [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G) (γ : G) (hγ : γ ∈ Q)
    (h1 : ∀ n ∈ N, γ * n * γ⁻¹ ∈ N) (h2 : ∀ n ∈ N, γ⁻¹ * n * γ ∈ N) (ν : Measure N) (𝓝 : Set N)
    (hν : ν.IsHaarMeasure) (hF : IsFundamentalDomain (Q.subgroupOf N) 𝓝 ν) (hv : ν 𝓝 = 1) :
    ∃ (ν' : Measure N) (𝓝' : Set N), (ν'.IsHaarMeasure ∧ IsFundamentalDomain (Q.subgroupOf N) 𝓝' ν' ∧ ν' 𝓝' = 1) ∧
      ∀ f : G → ℂ, ∫ n in 𝓝', f n ∂ν' = ∫ n in 𝓝, f (γ⁻¹ * n * γ) ∂ν := by sorry
