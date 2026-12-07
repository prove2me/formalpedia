-- Prove2me | Theorems.hex_0b.hex_25.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_iter_val
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.iter_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:12.384148+00:00
-- url     : https://prove2.me/theorems/0b25bbdd-ca89-5857-87a4-682f2e73e526
-- title:
--   Log Gal: iter val
-- statement:
--   The Log Gal construction uses the iter val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L250-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L250-L289

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.iter_val (E : PerEnv S F ϖ) (h : R →+* B) (hh : ∀ c, h c ∈ S) (π : R) (hπ : h π = ϖ)
    {q : ℕ} (hq : 2 ≤ q) (φ : PowerSeries R) (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ)
    (σ : B →+* B) (hσS : ∀ s ∈ S, σ s ∈ S) (hσϖ : σ ϖ = ϖ) (Q : S)
    (hnil : ∀ k m, IsNilpotent (Ideal.Quotient.mk (nearI S F E.mem k m) Q))
    (hev : ∀ m, EvalMod S F ϖ h φ Q (σ Q) m) (n k m : ℕ) :
    ∃ y r : S, (y : B) = ltIter ϖ q n Q ∧ (r : B) = σ (ltIter ϖ q n Q) ∧
      ∃ D, Ideal.Quotient.mk (nearI S F E.mem k m) y ^ D = 0 ∧
        tev (gq E h hh k m) (Ideal.Quotient.mk _ y) D φ = Ideal.Quotient.mk _ r := by sorry
