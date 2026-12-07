-- Prove2me | Theorems.hex_34.hex_24.Thm_GlobalTheory_CompanionTheory_LTPer_mem_FB_of_near
-- name    : GlobalTheory.CompanionTheory.LTPer.mem_FB_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:36.72939+00:00
-- url     : https://prove2.me/theorems/342430f8-54ea-5866-9813-d0144beed9de
-- title:
--   LTPer: mem FB of near
-- statement:
--   The LTPer construction uses the mem FB of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFBOfNear.lean#L130-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFBOfNear.lean#L130-L170

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer

theorem GlobalTheory.CompanionTheory.LTPer.mem_FB_of_near {l : ℕ} [Fact l.Prime] (S : Subring (Formalism.Per6.BdRp l)) (T : Finset (Formalism.Per6.BdRp l))
    (hS : ∀ s ∈ S, ∃ a : Formalism.Per6.BdRp l → Wl l, s = ∑ t ∈ T, t * wB l (a t)) (k : ℕ)
    (x : Formalism.Per6.BdRp l) (h : ∀ m : ℕ, ∃ s ∈ S, x - (l : Formalism.Per6.BdRp l) ^ m * s ∈ FB l k) :
    x ∈ FB l k := by sorry
