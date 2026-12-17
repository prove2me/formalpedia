-- Prove2me | Theorems.hex_1b.hex_3e.Thm_GlobalTheory_ModelLiftConj_ringOfIntegers_hom_injective
-- name    : GlobalTheory.ModelLiftConj.ringOfIntegers_hom_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:50:36.248792+00:00
-- url     : https://prove2.me/theorems/1b3e5967-3b24-52d4-aba2-62e22898755c
-- title:
--   Model Lift Conj: ring Of Integers hom injective
-- statement:
--   The Model Lift Conj construction uses the ring Of Integers hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightConjugationCompatibility.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightConjugationCompatibility.lean#L15-L27

import Mathlib
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNorms
import Definitions.hex_95.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightConjugationCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.ModelLiftConj

theorem GlobalTheory.ModelLiftConj.ringOfIntegers_hom_injective (F : Type) [Field F] [NumberField F] (σ : 𝓞 F →+* ℂ) :
    Function.Injective σ := by sorry
