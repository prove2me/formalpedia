-- Prove2me | solution 1 for GlobalTheory.LastSteps.char_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:13.228648+00:00
-- url     : https://prove2.me/submissions/86b8d6d6-e435-4564-a68b-26c0e50f9333

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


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
variable {K : Type} [Field K]
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (u : (𝓞 E ⧸ P.asIdeal)ˣ) : ((χ u : Kˣ) : K) ^ (qOf P - 1) = 1 := by
  have := P.isMaximal
  have h : Nat.card (𝓞 E ⧸ P.asIdeal)ˣ = qOf P - 1 := by
    letI := Ideal.Quotient.field P.asIdeal
    rw [Nat.card_units]
    rfl
  rw [← h, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
end GlobalTheory.LastSteps
