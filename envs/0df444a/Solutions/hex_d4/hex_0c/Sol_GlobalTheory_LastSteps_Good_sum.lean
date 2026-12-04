-- Prove2me | solution 1 for GlobalTheory.LastSteps.Good.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:50:24.824873+00:00
-- url     : https://prove2.me/submissions/0781fec4-7a82-4cd7-8054-adabf93f8519

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)} {V W U : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup U] [Module E U]
namespace GlobalTheory.LastSteps
namespace Good
theorem _root_.solution {H : Set V} {ι : Type} (s : Finset ι) {Φ : ι → V → K} (h : ∀ i ∈ s, Good P H (Φ i)) :
    Good P H fun x => ∑ i ∈ s, Φ i x :=
  ⟨fun x hx => by
    obtain ⟨i, hi, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact (h i hi).1 _ h0, fun x z hz => Finset.sum_congr rfl fun i hi => (h i hi).2.1 _ _ hz,
    fun x => sum_mem fun i hi => (h i hi).2.2 _⟩
end Good
end GlobalTheory.LastSteps
