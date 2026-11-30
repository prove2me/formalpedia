-- Prove2me | Theorems.hex_27.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AutomorphismGroupTopologies_onQ_mk
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.onQ_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:44.328413+00:00
-- url     : https://prove2.me/theorems/27812da6-5cb4-5803-be84-40318164e067
-- title:
--   Automorphism Group Topologies: on Q mk
-- statement:
--   The Automorphism Group Topologies construction uses the on Q mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspFormLaws.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspFormLaws.lean#L63-L68

import Mathlib
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.onQ_mk (V : HSpace E r) (φ : GA F V → ℂ) (h : ∀ γ ∈ ratG F V, ∀ g, φ (γ * g) = φ g) (g : GA F V) :
    onQ F V φ (autMk F V g) = φ g := by sorry
