-- Prove2me | Theorems.hex_1c.hex_25.Thm_GlobalTheory_FinPl_latV_eq_off_finite
-- name    : GlobalTheory.FinPl.latV_eq_off_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:07:51.775235+00:00
-- url     : https://prove2.me/theorems/1c251758-363c-596f-95da-8c215d411a1c
-- title:
--   Fin Pl: lat V eq off finite
-- statement:
--   The Fin Pl construction uses the lat V eq off finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticesAgreeAlmostEverywhere.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticesAgreeAlmostEverywhere.lean#L117-L127

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinPl
variable {D : D7}

theorem GlobalTheory.FinPl.latV_eq_off_finite : ∀ (D : D7) (S : HSp D) (L M : Lat S), Submodule.IsLattice D.host.E L →
    Submodule.IsLattice D.host.E M → ∃ T : Finset (Pl D), ∀ v, v ∉ T → latV S L (· = v) = latV S M (· = v) := by sorry
