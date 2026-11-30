-- Prove2me | Theorems.hex_24.hex_57.Thm_GlobalTheory_PrismModel_subsingleton_vecExt_mu
-- name    : GlobalTheory.PrismModel.subsingleton_vecExt_mu
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:57.649508+00:00
-- url     : https://prove2.me/theorems/24579b30-dbbd-56c8-a996-85d2c16ba56a
-- title:
--   Prism Model: subsingleton vec Ext mu
-- statement:
--   The Prism Model construction uses the subsingleton vec Ext mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L181-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCobOneOfIntegral.lean#L181-L202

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
variable {O A : Type} [CommRing O] [CommRing A] [Bialgebra O A]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.PrismModel.subsingleton_vecExt_mu [IsDomain O] (hp : (p : O) ≠ 0) :
    Subsingleton (PDivGroup.mu p O).VecExt := by sorry
