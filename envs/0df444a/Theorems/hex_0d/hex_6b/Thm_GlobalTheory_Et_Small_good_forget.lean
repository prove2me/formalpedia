-- Prove2me | Theorems.hex_0d.hex_6b.Thm_GlobalTheory_Et_Small_good_forget
-- name    : GlobalTheory.Et.Small.good_forget
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:34.500142+00:00
-- url     : https://prove2.me/theorems/0d6b5a37-82c7-583e-b901-009bb25dd33b
-- title:
--   Small: good forget
-- statement:
--   The Small construction uses the good forget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L177-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L177-L205

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃

theorem GlobalTheory.Et.Small.good_forget {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (S : Type 1) [CommRing S]
    [Module.Flat ℤ S] [HasSheafify J (ModuleCat.{1} S)] : Good (sheafCompose J (forget₂ (ModuleCat.{1} S) Ab.{1})) := by sorry
