-- Prove2me | Theorems.hex_32.hex_92.Thm_GlobalTheory_Proof_HoweThetaLiftComponents_exists_inner_ne_zero
-- name    : GlobalTheory.Proof.HoweThetaLiftComponents.exists_inner_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:11:51.307861+00:00
-- url     : https://prove2.me/theorems/329285dd-8f75-45b8-9a38-44c428f1d7a6
-- title:
--   Howe Theta Lift Components: exists inner ne zero
-- statement:
--   The Howe Theta Lift Components construction uses the exists inner ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweThetaLiftComponents.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweThetaLiftComponents.lean#L32-L41

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaGramMatrix
import Definitions.hex_cf.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.HoweThetaLiftComponents
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh

theorem GlobalTheory.Proof.HoweThetaLiftComponents.exists_inner_ne_zero {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : ι → Submodule ℂ V) (htop : ⨆ k, U k = ⊤) (x : V) (hx : x ≠ 0) :
    ∃ k, ∃ y ∈ U k, inner ℂ y x ≠ 0 := by sorry
