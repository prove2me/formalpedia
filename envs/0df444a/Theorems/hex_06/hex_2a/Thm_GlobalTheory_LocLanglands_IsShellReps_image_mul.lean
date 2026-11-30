-- Prove2me | Theorems.hex_06.hex_2a.Thm_GlobalTheory_LocLanglands_IsShellReps_image_mul
-- name    : GlobalTheory.LocLanglands.IsShellReps.image_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:34.794805+00:00
-- url     : https://prove2.me/theorems/062a4a30-62b3-54d1-93e8-b55486ca2b64
-- title:
--   Is Shell Reps: image mul
-- statement:
--   The Is Shell Reps construction uses the image mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L108-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L108-L125

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open scoped Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.LocLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical

theorem GlobalTheory.LocLanglands.IsShellReps.image_mul {c : kˣ} {a : ℕ} {R : Finset kˣ} (h : IsShellReps c a R) {u : kˣ}
    (hu : valuation k (u : k) = 1) : IsShellReps c a (R.image (u * ·)) := by sorry
