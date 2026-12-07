-- Prove2me | Theorems.hex_31.hex_91.Thm_GlobalTheory_UnitU_isMulRightInvariant_of_fundamentalDomain
-- name    : GlobalTheory.UnitU.isMulRightInvariant_of_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:45.953962+00:00
-- url     : https://prove2.me/theorems/3191a155-db9c-5815-b668-5cd0b1997c6a
-- title:
--   Unit U: is Mul Right Invariant of fundamental Domain
-- statement:
--   The Unit U construction uses the is Mul Right Invariant of fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMulRightInvariantOfFundamentalDomain.lean#L206-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMulRightInvariantOfFundamentalDomain.lean#L206-L238

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}

theorem GlobalTheory.UnitU.isMulRightInvariant_of_fundamentalDomain {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] (Γ : Subgroup G) [Countable Γ]
    (ν : Measure G) [ν.IsHaarMeasure] {𝓤 : Set G} (h : IsFundamentalDomain Γ 𝓤 ν) (h0 : ν 𝓤 ≠ 0) (h1 : ν 𝓤 ≠ ⊤) :
    ν.IsMulRightInvariant := by sorry
