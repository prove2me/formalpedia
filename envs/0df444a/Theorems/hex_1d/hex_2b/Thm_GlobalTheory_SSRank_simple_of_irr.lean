-- Prove2me | Theorems.hex_1d.hex_2b.Thm_GlobalTheory_SSRank_simple_of_irr
-- name    : GlobalTheory.SSRank.simple_of_irr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:45:18.461075+00:00
-- url     : https://prove2.me/theorems/1d2b782b-4d59-5d3d-83e4-ba1517146631
-- title:
--   SSRank: simple of irr
-- statement:
--   The SSRank construction uses the simple of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L180-L188

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.simple_of_irr {m : ℕ} (ρ : Γ →* GL (Fin m) K) (h : IsIrrSub ρ ⊤) :
    IsSimpleModule (MonoidAlgebra K Γ) (glRep ρ).asModule := by sorry
