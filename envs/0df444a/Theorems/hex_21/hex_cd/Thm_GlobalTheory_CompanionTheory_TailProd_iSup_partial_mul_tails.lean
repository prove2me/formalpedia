-- Prove2me | Theorems.hex_21.hex_cd.Thm_GlobalTheory_CompanionTheory_TailProd_iSup_partial_mul_tails
-- name    : GlobalTheory.CompanionTheory.TailProd.iSup_partial_mul_tails
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:06:40.208498+00:00
-- url     : https://prove2.me/theorems/21cde28b-c980-5339-a816-4f1ab5df2c46
-- title:
--   Tail Prod: i Sup partial mul tails
-- statement:
--   The Tail Prod construction uses the i Sup partial mul tails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupFiniteProductTailLimit.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupFiniteProductTailLimit.lean#L51-L79

import Mathlib
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_1d.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TprodComplementSplitFinset
import Definitions.hex_a1.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentity
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TailProd

theorem GlobalTheory.CompanionTheory.TailProd.iSup_partial_mul_tails : ∀ (ι : Type) [DecidableEq ι] (Mv τ p : ι → ℝ) (S : Finset ι),
    Summable (fun v => |Mv v - 1|) → Summable (fun v => |τ v - 1|) → Summable (fun v => |p v - 1|) →
    (∀ v, 0 ≤ Mv v) → (∀ v, 0 ≤ τ v) → (∀ v, 0 ≤ p v) → (∀ v, v ∉ S → τ v * p v ≤ Mv v) →
    ⨆ S' : Finset ι, ENNReal.ofReal ((∏ v ∈ (S ∪ S') \ S, Mv v) *
      ((∏' v : {v // v ∉ S ∪ S'}, τ v.1) * ∏' v : {v // v ∉ S ∪ S'}, p v.1)) =
      ENNReal.ofReal (∏' v : {v // v ∉ S}, Mv v.1) := by sorry
