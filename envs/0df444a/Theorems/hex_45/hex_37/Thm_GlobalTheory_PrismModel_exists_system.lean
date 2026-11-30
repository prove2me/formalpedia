-- Prove2me | Theorems.hex_45.hex_37.Thm_GlobalTheory_PrismModel_exists_system
-- name    : GlobalTheory.PrismModel.exists_system
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:54.022663+00:00
-- url     : https://prove2.me/theorems/4537be86-f166-5dca-82f2-c6d2e8762469
-- title:
--   Prism Model: exists system
-- statement:
--   The Prism Model construction uses the exists system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L72-L87

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.PrismModel.exists_system (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C]
    [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] (O : Type) [CommRing O] [Algebra O C]
    (H : IsIntegers O C) [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] :
    ∃ ε : PreTilt O p, IsPrimitiveSystem ε := by sorry
