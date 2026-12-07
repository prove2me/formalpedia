-- Prove2me | Theorems.hex_1a.hex_aa.Thm_GlobalTheory_TameEig_wild_mem_Ine
-- name    : GlobalTheory.TameEig.wild_mem_Ine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:34.742393+00:00
-- url     : https://prove2.me/theorems/1aaa957b-3b80-5e27-9ef0-aa9a05337e82
-- title:
--   Tame Eig: wild mem Ine
-- statement:
--   The Tame Eig construction uses the wild mem Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPeriodOfLocalGlobal.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPeriodOfLocalGlobal.lean#L28-L42

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSemisimpleGaloisRepWeightsStatement
import Definitions.hex_4c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatchStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePowStatement
import Definitions.hex_4c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOneStatement
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameEig
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology

theorem GlobalTheory.TameEig.wild_mem_Ine {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (A : ValuationSubring Ω)
    (σ : G E Ω) (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) : σ ∈ Ine (F := E) A := by sorry
