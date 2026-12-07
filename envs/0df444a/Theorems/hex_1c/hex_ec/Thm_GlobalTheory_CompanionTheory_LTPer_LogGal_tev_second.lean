-- Prove2me | Theorems.hex_1c.hex_ec.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_tev_second
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.tev_second
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:15.156994+00:00
-- url     : https://prove2.me/theorems/1cecafaa-f0be-5bc4-9336-9814e49f5c6e
-- title:
--   Log Gal: tev second
-- statement:
--   The Log Gal construction uses the tev second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L291-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L291-L306

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.tev_second {A : Type} [CommRing A] (g : R →+* A) {y : A} {D : ℕ} (hy : y ^ D = 0)
    (φ : PowerSeries R) (h0 : PowerSeries.constantCoeff φ = 0) :
    ∃ W, tev g y D φ = g (PowerSeries.coeff 1 φ) * y + y ^ 2 * W := by sorry
