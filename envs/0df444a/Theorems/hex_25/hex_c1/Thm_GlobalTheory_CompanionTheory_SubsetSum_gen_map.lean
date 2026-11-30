-- Prove2me | Theorems.hex_25.hex_c1.Thm_GlobalTheory_CompanionTheory_SubsetSum_gen_map
-- name    : GlobalTheory.CompanionTheory.SubsetSum.gen_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T12:16:08.598428+00:00
-- url     : https://prove2.me/theorems/25c1e494-30c5-4c65-b663-ae810e33d614
-- title:
--   Subset Sum: gen map
-- statement:
--   The Subset Sum construction uses the gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L165-L167

import Mathlib
import Definitions.hex_d1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSubsetSumVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubsetSum

theorem GlobalTheory.CompanionTheory.SubsetSum.gen_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (d : ℕ) (c : Fin d → S) :
    (gen d c).map f = gen d (fun i => f (c i)) := by sorry
