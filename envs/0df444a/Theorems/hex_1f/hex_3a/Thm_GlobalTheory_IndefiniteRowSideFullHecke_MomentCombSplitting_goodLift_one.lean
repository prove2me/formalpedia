-- Prove2me | Theorems.hex_1f.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_goodLift_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:09.020848+00:00
-- url     : https://prove2.me/theorems/1f3aeb0a-a8a0-512f-8fa5-9e212ef58764
-- title:
--   Moment Comb Splitting: good Lift one
-- statement:
--   The Moment Comb Splitting construction uses the good Lift one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L153-L156

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_one (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (n : ℕ)
    (A : Matrix (Fin N') (Fin N) D.host.E) : GoodLift D lam cc δ L L' 1 n A ↔ AdmLift D lam cc δ L L' n A := by sorry
