-- Prove2me | Theorems.hex_2e.hex_27.Thm_GlobalTheory_EtC_FlatLoc_flat_dvd
-- name    : GlobalTheory.EtC.FlatLoc.flat_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:24:09.045198+00:00
-- url     : https://prove2.me/theorems/2e27d7d0-a6e5-5d7e-b1a5-3fa587f50f3a
-- title:
--   Flat Loc: flat dvd
-- statement:
--   The Flat Loc construction uses the flat dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFlatEtaleSheafLocallyDivisible.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFlatEtaleSheafLocallyDivisible.lean#L22-L40

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_b2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFlatEtaleSheafLocallyDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatLoc

theorem GlobalTheory.EtC.FlatLoc.flat_dvd (Q q e : ℕ) [NeZero Q] (hQ : q * e = Q) (N : Type*) [AddCommGroup N]
    [Module (ULift.{1} (ZMod Q)) N] [Module.Flat (ULift.{1} (ZMod Q)) N] (n : N) (hn : e • n = 0) :
    ∃ n' : N, n = q • n' := by sorry
