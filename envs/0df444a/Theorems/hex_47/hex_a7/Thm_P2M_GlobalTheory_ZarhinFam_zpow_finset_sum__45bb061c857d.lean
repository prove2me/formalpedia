-- Prove2me | Theorems.hex_47.hex_a7.Thm_P2M_GlobalTheory_ZarhinFam_zpow_finset_sum__45bb061c857d
-- name    : P2M_GlobalTheory_ZarhinFam_zpow_finset_sum__45bb061c857d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:39:34.777097+00:00
-- url     : https://prove2.me/theorems/47a7589a-8be2-55f0-adbf-9c32afdd934d
-- title:
--   P2 M Global Theory Zarhin Fam zpow finset sum  45bb061c857d: P2 M Global Theory Zarhin Fam zpow finset sum  45bb061c857d
-- statement:
--   The P2 M Global Theory Zarhin Fam zpow finset sum  45bb061c857d construction uses the P2 M Global Theory Zarhin Fam zpow finset sum  45bb061c857d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L8-L13

import Mathlib
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem P2M_GlobalTheory_ZarhinFam_zpow_finset_sum__45bb061c857d {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (e : ι → ℤ) :
    a ^ (∑ k ∈ s, e k) = ∏ k ∈ s, a ^ e k := by sorry

alias «GlobalTheory».«ZarhinFam».«zpow_finset_sum'» := P2M_GlobalTheory_ZarhinFam_zpow_finset_sum__45bb061c857d
