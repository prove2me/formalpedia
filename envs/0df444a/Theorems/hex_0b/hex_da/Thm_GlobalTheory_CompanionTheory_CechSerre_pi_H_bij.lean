-- Prove2me | Theorems.hex_0b.hex_da.Thm_GlobalTheory_CompanionTheory_CechSerre_pi_H_bij
-- name    : GlobalTheory.CompanionTheory.CechSerre.pi_H_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:38.522145+00:00
-- url     : https://prove2.me/theorems/0bdafe3f-b5b0-5d31-ad4e-8e46e89d5c31
-- title:
--   Cech Serre: pi H bij
-- statement:
--   The Cech Serre construction uses the pi H bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L144-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L144-L184

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre

theorem GlobalTheory.CompanionTheory.CechSerre.pi_H_bij : ∀ {R : Type} [CommRing R] {A : Cx.{w} R} {I : Type} (B : I → Cx.{w} R) (φ : ∀ i, Cx.Hom A (B i) (RingHom.id R)), (∀ q, Function.Bijective (fun (x : A.X q) i => (φ i).f q x)) → ∀ q, Function.Bijective (fun (x : A.H q) i => (φ i).mapH q x) := by sorry
