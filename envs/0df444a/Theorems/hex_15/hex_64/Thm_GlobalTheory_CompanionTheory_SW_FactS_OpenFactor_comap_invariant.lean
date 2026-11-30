-- Prove2me | Theorems.hex_15.hex_64.Thm_GlobalTheory_CompanionTheory_SW_FactS_OpenFactor_comap_invariant
-- name    : GlobalTheory.CompanionTheory.SW.FactS.OpenFactor.comap_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:12:01.144283+00:00
-- url     : https://prove2.me/theorems/1564d556-c2de-52df-a4dc-fda055b95ae1
-- title:
--   Open Factor: comap invariant
-- statement:
--   The Open Factor construction uses the comap invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHaarMeasure.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHaarMeasure.lean#L20-L30

import Mathlib
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
import Definitions.hex_f0.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHaarMeasure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FactS GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem GlobalTheory.CompanionTheory.SW.FactS.OpenFactor.comap_invariant {e : Y → X} (he : MeasurableEmbedding e) {a : X → X} {a' : Y → Y}
    (ha : Measurable a) (ha' : Measurable a') (hcomm : ∀ y, e (a' y) = a (e y)) {μ : Measure X}
    (hμ : μ (Set.range e)ᶜ = 0) (hinv : μ.map a = μ) : (μ.comap e).map a' = μ.comap e := by sorry
