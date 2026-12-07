-- Prove2me | Theorems.hex_0f.hex_22.Thm_GlobalTheory_CompanionTheory_LTPer_PowerSeriesSum_adic_sum_exists
-- name    : GlobalTheory.CompanionTheory.LTPer.PowerSeriesSum.adic_sum_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:59:18.511786+00:00
-- url     : https://prove2.me/theorems/0f22db3f-f8f5-563e-bd33-8c30245e2c4b
-- title:
--   Power Series Sum: adic sum exists
-- statement:
--   The Power Series Sum construction uses the adic sum exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdicSumExists.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdicSumExists.lean#L10-L45

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.PowerSeriesSum

theorem GlobalTheory.CompanionTheory.LTPer.PowerSeriesSum.adic_sum_exists {W : Type} [CommRing W] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : W)}) W] (N : ℕ) (hN : 0 < N) (b : ℕ → W) :
    ∃ L : W, ∀ M, ∃ c : W,
      L - ∑ n ∈ Finset.range M, (p : W) ^ (n / N) * b n = (p : W) ^ (M / N) * c := by sorry
