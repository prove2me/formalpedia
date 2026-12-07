-- Prove2me | Theorems.hex_03.hex_a5.Thm_GlobalTheory_UnipMassHerm_exists_fundDom_pos_finite
-- name    : GlobalTheory.UnipMassHerm.exists_fundDom_pos_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:23.63405+00:00
-- url     : https://prove2.me/theorems/03a52877-3930-5017-9a05-54d136f560fd
-- title:
--   Unip Mass Herm: exists fund Dom pos finite
-- statement:
--   The Unip Mass Herm construction uses the exists fund Dom pos finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExists.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExists.lean#L15-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMassHerm

theorem GlobalTheory.UnipMassHerm.exists_fundDom_pos_finite {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]
    [DiscreteTopology Γ] (K : Set G) (hK : IsCompact K) (hcov : ∀ g : G, ∃ γ : Γ, γ • g ∈ K) (μ : Measure G)
    [μ.IsHaarMeasure] : ∃ 𝓕 : Set G, IsFundamentalDomain Γ 𝓕 μ ∧ μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤ := by sorry
