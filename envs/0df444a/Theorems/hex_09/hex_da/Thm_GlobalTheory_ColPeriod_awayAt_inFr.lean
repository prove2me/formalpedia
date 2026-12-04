-- Prove2me | Theorems.hex_09.hex_da.Thm_GlobalTheory_ColPeriod_awayAt_inFr
-- name    : GlobalTheory.ColPeriod.awayAt_inFr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:20:51.999303+00:00
-- url     : https://prove2.me/theorems/09daada5-c1ad-5e4f-b70c-e4ffad7f5dc1
-- title:
--   Col Period: away At in Fr
-- statement:
--   The Col Period construction uses the away At in Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfMemZmu.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfMemZmu.lean#L52-L57

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)} {f : Sp E a ≃ₗ[E] Sp E a} {f' : Sp E b ≃ₗ[E] Sp E b}

theorem GlobalTheory.ColPeriod.awayAt_inFr [NumberField K] (hf : ∀ x, f x ∈ localization₂ P.asIdeal N ↔ x ∈ stdAt E a P)
    (hf' : ∀ x, f' x ∈ localization₂ P.asIdeal N' ↔ x ∈ stdAt E b P) {w : HeightOneSpectrum (𝓞 K)} {B : ℕ} {Φ : HomE E a b → K}
    (h : AwayAt P w B (stdLat E a) (stdLat E b) Φ) : AwayAt P w B N N' fun x => Φ (inFr f f' x) := by sorry
