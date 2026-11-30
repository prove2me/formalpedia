-- Prove2me | Theorems.hex_36.hex_17.Thm_GlobalTheory_DieudonneSandwich_reduction_generates
-- name    : GlobalTheory.DieudonneSandwich.reduction_generates
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:53:57.764105+00:00
-- url     : https://prove2.me/theorems/3617bc36-f441-582d-929b-438ecee8e784
-- title:
--   Dieudonne Sandwich: reduction generates
-- statement:
--   The Dieudonne Sandwich construction uses the reduction generates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L65-L70

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta

theorem GlobalTheory.DieudonneSandwich.reduction_generates {A O M D : Type*} [CommRing A] [CommRing O] [AddCommGroup M]
    [Module A M] [AddCommGroup D] [Module O D] {θ : A →+* O} (r : M →ₛₗ[θ] D)
    (e : M ≃ₗ[A] A) (m : M) : r m = θ (e m) • r (e.symm 1) := by sorry
