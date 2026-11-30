-- Prove2me | Theorems.hex_1f.hex_ed.Thm_GlobalTheory_ConstPart_sumE_apply
-- name    : GlobalTheory.ConstPart.sumE_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:08.506271+00:00
-- url     : https://prove2.me/theorems/1feda24a-27cf-5deb-81f5-65cdaa06031c
-- title:
--   Const Part: sum E apply
-- statement:
--   The Const Part construction uses the sum E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentConstPart.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentConstPart.lean#L139-L140

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraResiduePointIdempotentsOverOCStatement
import Definitions.hex_03.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSectionStatement
import Definitions.hex_17.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentConstPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstPart
open Classical
variable {O : Type} [CommRing O] [IsLocalRing O]
variable {A : Type} [CommRing A] [Algebra O A] {e : (A →ₐ[O] IsLocalRing.ResidueField O) → A}
  [Fintype (A →ₐ[O] IsLocalRing.ResidueField O)]

theorem GlobalTheory.ConstPart.sumE_apply (he : IdemData A e) (f : (A →ₐ[O] IsLocalRing.ResidueField O) → O) :
    sumE he f = ∑ c, f c • e c := by sorry
