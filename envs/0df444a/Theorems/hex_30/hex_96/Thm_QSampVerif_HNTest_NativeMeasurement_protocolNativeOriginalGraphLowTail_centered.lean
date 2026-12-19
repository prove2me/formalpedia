-- Prove2me | Theorems.hex_30.hex_96.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativeOriginalGraphLowTail_centered
-- name    : QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphLowTail_centered
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-19T13:03:24.863196+00:00
-- url     : https://prove2.me/theorems/309607f6-f721-57ce-8e13-172371e967ff
-- title:
--   Centered low-tail estimate for the original ranked graph
-- statement:
--   For the original low-tail graph readout, the fitted native preparation and recorded graph inputs provide the hypotheses of the visible-row comparison. The theorem bounds the centered low-tail contributions over the two output arms.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalGraphLowTailCentered.lean#L32-L358

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd
import Definitions.hex_4d.hex_49.Def_CVQC_GraphState_4f17062342
import Definitions.hex_86.hex_8a.Def_CVQC_GraphState_0f6edd23c5

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 14300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RealCompilerLayout
open FourRosterReplay TriorthogonalCCZ TrapCode
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S

private abbrev FourRef (lam : ℕ) (C : TargetCircuit) :=
  (OriginalRosterCCZRows (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) (protocolPreparationJobs lam C) → Bool) × Unit

theorem QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphLowTail_centered
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    {beforeCCZ : ClassicalVerifier} {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (lam : ℕ) (C : TargetCircuit) (hv : 1 ≤ TargetOriginalCodeLevel lam C)
    (hFourAv : ∀ (P : Prover) tape, ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep
      (Ref := FourRef lam C) suffix offset physicalBase pubFamily lam C P tape)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (TargetOriginalCodeLevel lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (TargetOriginalCodeLevel lam C) ≤ protocolFourReportSlots lam C)
    (hDepth : 0 < TargetOriginalTreeDepth lam C)
    (hStartSpec : ∀ prover tape, ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b)
      (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := V) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := pubFamily) (split := split) (tracks := tracks) lam C prover tape slots hDepth)
    (hAcceptFront : ∀ tape τ, (V.output (V.view (commonInput lam C) tape τ)).isSome = true →
      (front.output (front.view (commonInput lam C) tape (τ.take (front.rounds (commonInput lam C))))).isSome = true)
    (hAcceptPrior : ∀ tape τ, (V.output (V.view (commonInput lam C) tape τ)).isSome = true →
      (prior.output (prior.view (commonInput lam C) tape (τ.take (prior.rounds (commonInput lam C))))).isSome = true)
    (hStartClock : prior.rounds (commonInput lam C) = beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C)
    (hNextPrior : ∀ tape (tr : Transcript), tr.length < prior.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = prior.next (prior.view (commonInput lam C) tape tr))
    (hPriorClock : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hTargetClock : V.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    {targetContext targetSeed : Str → Str}
    (spec : OriginalForestActualRuntime (Vfy := V) (prior := prior) (Pprep := Pprep)
      (context := targetContext) (seed := targetSeed) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C)) :
    ProtocolNativeOriginalGraphLowTailSpec (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := pubFamily) hLayout lam C := by sorry
