-- Prove2me | Theorems.hex_14.hex_9b.Thm_GlobalTheory_EigTwist_isSSRep_sumL
-- name    : GlobalTheory.EigTwist.isSSRep_sumL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:13.703478+00:00
-- url     : https://prove2.me/theorems/149bd992-4d3c-5588-a639-c5fabc7bda93
-- title:
--   Eig Twist: is SSRep sum L
-- statement:
--   The Eig Twist construction uses the is SSRep sum L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigencharacterOfSummandCharZero.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigencharacterOfSummandCharZero.lean#L17-L21

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_d4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigencharacterOfSummandCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.EigTwist
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem GlobalTheory.EigTwist.isSSRep_sumL : ∀ L : List (Σ m : ℕ, Γ →* GL (Fin m) K), (∀ p ∈ L, IsSSRep p.2) →
    IsSSRep (sumL L).2
  := by sorry
