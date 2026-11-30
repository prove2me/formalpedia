-- Prove2me | Theorems.hex_0a.hex_64.Thm_GlobalTheory_TateResidue_conv_eq_one_of_mul
-- name    : GlobalTheory.TateResidue.conv_eq_one_of_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:54:03.971381+00:00
-- url     : https://prove2.me/theorems/0a64f98c-8449-5a01-a25a-662d5849df16
-- title:
--   Tate Residue: conv eq one of mul
-- statement:
--   The Tate Residue construction uses the conv eq one of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupResidueFieldTateLevelSection.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupResidueFieldTateLevelSection.lean#L13-L17

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomLiftResiduePointFiniteFlatStatement
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.TateResidue
open WithConv

theorem GlobalTheory.TateResidue.conv_eq_one_of_mul {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (G : PDivGroup p O)
    {B : Type} [CommRing B] [Algebra O B] (n : ℕ) (a b : WithConv (G.A n →ₐ[O] B))
    (h : a * b = b) : a = 1 := by sorry
